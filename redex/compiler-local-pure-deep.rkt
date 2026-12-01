#lang racket

(provide CompilerLocalPureDeep compile run-compiler run-type
         compile-and-run/local-pure-deep)

(require redex/reduction-semantics)

(require "contracts.rkt")
;; Every flat monitor installs a deep handler at its point of use.
(require "effects.rkt")

(define-union-language CompilerLocalPureDeep (C: Contracts) (E: Effects))

(define-metafunction CompilerLocalPureDeep
  extend : C:Γ C:x C:τ -> C:Γ
  [(extend ((C:x_1 C:τ_1) ...) C:x C:τ)
   ((C:x C:τ) (C:x_1 C:τ_1) ...)])

(define-metafunction CompilerLocalPureDeep
  lookup : C:Γ C:x -> C:τ
  [(lookup ((C:x_1 C:τ_1) ... (C:x C:τ) (C:x_2 C:τ_2) ...) C:x) C:τ])

;; Experimental syntactic encoding, NOT an effect-adding translation: source
;; arrows (A -> B) become target arrows (A* -> () B*), recursively through
;; arrows, tuples and references. All generated lambda/handler/perform row
;; annotations are empty; 𝒞 remains the check operation name; its effect is con.
;; Each flat monitor evaluates its value, then its predicate, under pure
;; let-bound lambdas outside the handler. The (con) handler body contains only
;; variable payload components, not arbitrary source computations. This is an
;; experimental encoding, not a proof of type or semantic preservation.
(define-metafunction CompilerLocalPureDeep
  translate-type : C:τ -> E:τ
  [(translate-type (C:τ_1 -> C:τ_2))
   ((translate-type C:τ_1) -> () (translate-type C:τ_2))]
  [(translate-type (t C:τ_1 C:τ_2))
   (t (translate-type C:τ_1) (translate-type C:τ_2))]
  [(translate-type (ref C:τ)) (ref (translate-type C:τ))]
  [(translate-type num) num]
  [(translate-type bool) bool]
  [(translate-type unit) unit])

(define-metafunction CompilerLocalPureDeep
  op-type : C:o -> ((C:τ ...) C:τ)
  [(op-type add) ((num num) num)]
  [(op-type sub) ((num num) num)]
  [(op-type mul) ((num num) num)]
  [(op-type div) ((num num) num)]

  [(op-type not)  ((bool) bool)]
  [(op-type and)  ((bool bool) bool)]
  [(op-type or)   ((bool bool) bool)]

  [(op-type pos?)   ((num) bool)]
  [(op-type neg?)   ((num) bool)]
  [(op-type zero?)  ((num) bool)]

  [(op-type lt)   ((num num) bool)]
  [(op-type lte)  ((num num) bool)]
  [(op-type gt)   ((num num) bool)]
  [(op-type gte)  ((num num) bool)]
  [(op-type eq)   ((num num) bool)]
  [(op-type neq)  ((num num) bool)])

(define-judgment-form CompilerLocalPureDeep
  #:mode (compile I I O O)
  #:contract (compile C:Γ C:e C:τ E:e)

  [(where C:τ (lookup C:Γ C:x))
   (where E:x ,(term C:x))
   ---------------------------- "C-VAR"
   (compile C:Γ C:x C:τ E:x)]

  [-------------------------- "C-NUM"
   (compile C:Γ C:n num C:n)]

  [--------------------------- "C-BOOL"
   (compile C:Γ C:b bool C:b)]

  [----------------------------- "C-UNIT"
   (compile C:Γ unit unit unit)]

  [(where C:Γ_new (extend C:Γ C:x C:τ_1))
   (compile C:Γ_new C:e C:τ_2 E:e_body)
   (where E:x ,(term C:x))
   (where E:τ_1 (translate-type C:τ_1))
   ------------------------------------------------------------------------ "C-Lambda"
   (compile C:Γ (λ C:x C:τ_1 C:e) (C:τ_1 -> C:τ_2) (λ () E:x E:τ_1 E:e_body))]

  [(compile C:Γ C:e_1 C:τ_1 E:e_1)
   (compile C:Γ C:e_2 C:τ_2 E:e_2)
   -------------------------------------------------------------- "C-Tuple"
   (compile C:Γ (t C:e_1 C:e_2) (t C:τ_1 C:τ_2) (t E:e_1 E:e_2))]

  [(compile C:Γ C:e (t C:τ_1 C:τ_2) E:e)
   ------------------------------------------ "C-Inj-Left"
   (compile C:Γ (injl C:e) C:τ_1 (injl E:e))]

  [(compile C:Γ C:e (t C:τ_1 C:τ_2) E:e)
   ------------------------------------------ "C-Inj-Right"
   (compile C:Γ (injr C:e) C:τ_2 (injr E:e))]

  [(compile C:Γ C:e_1 bool E:e_1)
   (compile C:Γ C:e_2 C:τ E:e_2)
   (compile C:Γ C:e_3 C:τ E:e_3)
   ---------------------------------------------------------------- "C-If"
   (compile C:Γ (if C:e_1 C:e_2 C:e_3) C:τ (if E:e_1 E:e_2 E:e_3))]

  [(where ((C:τ_arg ...) C:τ_out) (op-type C:o))
   (compile C:Γ C:e C:τ_arg E:e) ...
   (where E:o ,(term C:o))
   -------------------------------------------------- "C-Delta"
   (compile C:Γ (C:o C:e ...) C:τ_out (E:o E:e ...))]

  [(compile C:Γ C:e_1 (C:τ_1 -> C:τ_2) E:e_1)
   (compile C:Γ C:e_2 C:τ_1 E:e_2)
   ------------------------------------------------ "C-App"
   (compile C:Γ (C:e_1 C:e_2) C:τ_2 (E:e_1 E:e_2))]

  [(compile C:Γ C:e_1 (C:τ -> bool) E:e_1)
   (compile C:Γ C:e_2 C:τ E:e_2)
   (where E:p ,(symbol->string (term C:k)))
   (where E:τ (translate-type C:τ))
   ;; Fresh in both compiled expressions and all annotations: the outer
   ;; binder scopes over the predicate and handler, the inner over the handler.
   ;; Call-by-value evaluates E:e_2 before E:e_1, matching MON-FLAT/CHECK.
   (where (E:x_value E:x_pred E:x_payload E:x_k E:α)
          ,(variables-not-in (term (C:Γ C:e_1 C:e_2 E:e_1 E:e_2 E:τ))
                             '(checked predicate payload k β)))
   ----------------------------------------------------- "C-Mon-Flat"
   (compile C:Γ (mon C:k C:l C:j (flat C:e_1) C:e_2) C:τ
            ((λ () E:x_value E:τ
                ((λ () E:x_pred (E:τ -> () bool)
                    (d-handle ()
                      ((𝒞
                        (Λ E:α
                          (λ () E:x_payload (t party (t (E:α -> () bool) E:α))
                            (λ () E:x_k (E:α -> () E:τ)
                              (if ((injl (injr E:x_payload)) (injr (injr E:x_payload)))
                                  (E:x_k (injr (injr E:x_payload)))
                                  (blame (injl E:x_payload))))))))
                      ((perform () 𝒞 E:τ)
                       (t (party E:p) (t E:x_pred E:x_value)))))
                 E:e_1))
             E:e_2))]

  ;; GUARD-FUNC swaps the domain parties, just like GUARD-DEP.
  [(compile C:Γ C:e (C:τ_1 -> C:τ_2) E:e_compiled)
   (where (C:x C:x_1) ,(variables-not-in (term (C:Γ C:e C:κ_1 C:κ_2)) '(x x_1)))
   (compile C:Γ
            (λ C:x_1 (C:τ_1 -> C:τ_2)
              (λ C:x C:τ_1
                (mon C:k C:l C:j C:κ_2
                     (C:x_1 (mon C:l C:k C:j C:κ_1 C:x)))))
            ((C:τ_1 -> C:τ_2) -> (C:τ_1 -> C:τ_2))
            E:e_4)

   --------------------------------------------------------------- "C-Mon-Func"
   (compile C:Γ
            (mon C:k C:l C:j (C:κ_1 -> C:κ_2) C:e)
            (C:τ_1 -> C:τ_2)
            ;; remember to evaluate the contract expression first
            (E:e_4 E:e_compiled))]

  ;; ((guard k l j (κ_1 ->i y κ_2) f) v)
  ;;   --> (mon k l j κ_2[y := (mon l j j κ_1 v)] (f (mon l k j κ_1 v)))
  ;;
  ;; Preserve that substitution literally.  In particular, do *not* bind the
  ;; checked argument to x_arg and reuse the binding in κ_2: each occurrence
  ;; of x_arg in the dependent range must re-run its monitor, just as it does
  ;; in ->contracts (and hence may matter for effectful values such as boxes).
  [(compile C:Γ C:e (C:τ_1 -> C:τ_2) E:e_compiled)
   (where (C:x C:x_1) ,(variables-not-in (term (C:Γ C:e C:κ_1 C:κ_2 C:x_arg)) '(x x_1)))
   (where C:κ_range
          (substitute C:κ_2 C:x_arg (mon C:l C:j C:j C:κ_1 C:x)))
   (compile C:Γ
            (λ C:x_1 (C:τ_1 -> C:τ_2)
              (λ C:x C:τ_1
                (mon C:k C:l C:j C:κ_range
                     (C:x_1 (mon C:l C:k C:j C:κ_1 C:x)))))
            ((C:τ_1 -> C:τ_2) -> (C:τ_1 -> C:τ_2))
            E:e_4)
   ----------------------------------------------------------------------- "C-Mon-Dep"
   (compile C:Γ
            (mon C:k C:l C:j (C:κ_1 ->i C:x_arg C:κ_2) C:e)
            (C:τ_1 -> C:τ_2)
            (E:e_4 E:e_compiled))]

  [(where C:x ,(variable-not-in (term (C:Γ C:e C:κ_1 C:κ_2)) 'x))
   (compile C:Γ C:e (t C:τ_1 C:τ_2) E:e_3)
   (where C:Γ_0 (extend C:Γ C:x (t C:τ_1 C:τ_2)))
   (compile C:Γ_0 (mon C:k C:l C:j C:κ_1 (injl C:x)) C:τ_1 E:e_1)
   (compile C:Γ_0 (mon C:k C:l C:j C:κ_2 (injr C:x)) C:τ_2 E:e_2)
   (where E:τ (translate-type (t C:τ_1 C:τ_2)))
   ------------------------------------------------------------------ "C-Mon-Tuple"
   (compile C:Γ
            (mon C:k C:l C:j (t C:κ_1 C:κ_2) C:e)
            (t C:τ_1 C:τ_2)
            ((λ () C:x E:τ (t E:e_1 E:e_2)) E:e_3))]
)

(define-metafunction CompilerLocalPureDeep
  run-compiler : C:e -> E:e
  [(run-compiler C:e_in) E:e_out
   (where (E:e_out E:e_extra ...) ,(judgment-holds (compile () C:e_in C:τ E:e) E:e))
   (side-condition (= 1 (length (term (E:e_out E:e_extra ...)))))])
(define-metafunction CompilerLocalPureDeep
  run-type : C:e -> C:τ
  [(run-type C:e_in) C:τ_out
   (where (C:τ_out C:τ_extra ...) ,(judgment-holds (compile () C:e_in C:τ E:e) C:τ))
   (side-condition (= 1 (length (term (C:τ_out C:τ_extra ...)))))])

;; No recursive or global wrapper is needed: each flat monitor has a frame.
(define (compile-and-run/local-pure-deep source)
  (define compiled (term (run-compiler ,source)))
  (apply-reduction-relation* ->effects (term (,compiled ()))))


(module+ test
  (require rackunit)

  ;; The check operation accepts a PURE predicate; this is a signature for
  ;; this encoding, not the effectful-predicate signature of local-deep.
  (define Σ-check
    (term ((con : (𝒞 -> (∀ α ((t party (t (α -> () bool) α)) -> () α)))))))
  (define (source-blame t)
    (match t
      [`(blame ,k ,_) k]
      [(? list?) (ormap source-blame t)]
      [_ #f]))
  (define (source-observation p)
    (match (apply-reduction-relation* ->contracts (term (,p ())))
      [(list (list e _)) (cond [(source-blame e) => (λ (k) `(blame ,k))]
                               [else e])]
      [other `(unexpected ,other)]))
  (define (target-observation p)
    (match (compile-and-run/local-pure-deep p)
      [(list (list `(blame (party ,p)) _)) `(blame ,(string->symbol p))]
      [(list (list e _)) e]
      [other `(unexpected ,other)]))
  (define (target-types e)
    (remove-duplicates (judgment-holds (⊢ ,Σ-check () ,e τ ()) τ)))

  (define basic (term (mon p q s (flat (λ x num true)) 7)))
  (define nested
    (term (mon outer q s (flat (λ x num true))
               (mon inner q s (flat (λ x num true)) 7))))
  (define nested-fail
    (term (mon outer q s (flat (λ x num true))
               (mon inner q s (flat (λ x num false)) 7))))
  (define predicate-app
    (term (mon p q s
               (flat ((λ f (num -> bool) f) (λ x num true))) 7)))
  (define value-app
    (term (mon p q s (flat (λ x num true)) ((λ x num x) 7))))
  (define predicate-nested
    (term (mon outer q s
               (flat (λ x num (mon inner q s (flat (λ b bool true)) true)))
               7)))
  (define dependent
    (term (((mon provider client site
                 ((flat (λ x num true)) ->i y
                  ((flat (λ z num true)) ->i w
                   (flat (λ r num (eq r (add y w))))))
                 (λ a num (λ b num (add a b)))) 2) 3)))
  (define domain-fail
    (term ((mon provider client site
                ((flat (λ x num false)) -> (flat (λ r num true)))
                (λ x num x)) 3)))
  (define order-counterexample
    (term (mon outer q s
               (flat (mon pred-party q s
                          (flat (λ f (num -> bool) false)) (λ x num true)))
               (mon value-party q s (flat (λ x num false)) 7))))
  (define cases
    (list (list (term 7) 7)
          (list basic 7)
          (list (term (mon p q s (flat (λ x num false)) 7)) '(blame p))
          (list nested 7) (list nested-fail '(blame inner))
          (list predicate-app 7) (list value-app 7)
          (list predicate-nested 7) (list dependent 5)
          (list domain-fail '(blame client))
          (list order-counterexample '(blame value-party))
          ;; Fresh target binders must not capture source variables with the
          ;; same spellings as the compiler's preferred binder names.
          (list (term ((λ checked num
                         (mon p q s (flat (λ x num (eq checked x))) 7)) 8))
                '(blame p))
          (list (term ((λ predicate num
                         (mon p q s (flat (λ x num (eq predicate x))) predicate)) 7))
                7)
          (list (term (mon p q s (t (flat (λ x num true))
                                    (flat (λ b bool true)))
                           (t 2 true))) '(t 2 true))))
  ;; Grammar, all annotations, operational results, and source agreement.
  (define (check-pure-encoding t)
    (match t
      [`(λ ,row ,_ ,_ ,_) (check-equal? row '())]
      [`(d-handle ,row ,_ ,_) (check-equal? row '())]
      [`(perform ,row ,_ ,_) (check-equal? row '())]
      [`(,_ -> ,row ,_) (check-equal? row '())]
      [`(s-handle . ,_) (fail-check "unexpected shallow handler")]
      [`(μ . ,_) (fail-check "unexpected recursive wrapper")]
      [_ (void)])
    (when (pair? t) (for-each check-pure-encoding t)))
  (for ([case (in-list cases)])
    (match-define (list p expected) case)
    (define compiled (term (run-compiler ,p)))
    (check-true (redex-match? Effects e compiled) (format "target syntax ~s" p))
    (check-pure-encoding compiled)
    (check-equal? (target-types compiled)
                  (list (term (translate-type ,(term (run-type ,p)))))
                  (format "target type ~s" p))
    (check-equal? (source-observation p) expected (format "source ~s" p))
    (check-equal? (target-observation p) expected (format "target ~s" p)))

  ;; Recursive arrow encoding even under tuples and references.
  (check-equal? (term (translate-type ((t (num -> bool) (ref (bool -> num)))
                                       -> (num -> bool))))
                (term ((t (num -> () bool) (ref (bool -> () num)))
                       -> () (num -> () bool))))
  (check-equal? (term (run-type ,basic)) 'num)
  ;; Check the exact two-let shape and that the handler payload refers only to
  ;; the two fresh bindings, while the nested check is the outer argument.
  (match (term (run-compiler ,nested))
    [`((λ () ,value num
         ((λ () ,predicate (num -> () bool)
            (d-handle () ((𝒞 ,_)) ((perform () 𝒞 num)
                              (t (party "outer") (t ,payload-pred ,payload-value)))))
          (λ () ,_ num true)))
       ((λ () ,_ num ,_) 7))
     (check-equal? payload-pred predicate)
     (check-equal? payload-value value)
     (check-not-equal? value predicate)]
    [other (fail-check (format "expected value-first nested let/handler shape: ~s" other))])

  ;; With row equality (not subeffecting), checking the handler body at (con)
  ;; now sees only a perform and value payload, while arbitrary computations
  ;; are checked at the pure row outside the handler.
  (for ([p (in-list (list basic nested nested-fail predicate-app value-app
                           predicate-nested dependent domain-fail))])
    (check-equal? (target-types (term (run-compiler ,p))) '(num)
                  (format "target type ~s" p)))

  ;; Both candidate computations blame: the monitored value must win, just as
  ;; it does in the source, even when the predicate expression itself blames.
  (check-equal? (source-observation order-counterexample) '(blame value-party))
  (check-equal? (target-observation order-counterexample) '(blame value-party))
  (check-equal? (target-types (term (run-compiler ,order-counterexample))) '(num)))
