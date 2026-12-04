#lang racket

;; Closed-program typing regressions for the local deep compiler. Source types
;; are synthesized by the compiler, not a separate source typing judgment.
(require rackunit redex/reduction-semantics
         "effects.rkt" (prefix-in deep: "compiler-local-deep.rkt"))

;; The operation is locally handled: its predicate and result are pure. The
;; con key declares which effect owns 𝒞; it is not an ambient or latent row.
(define Σ-check
  (term ((con : (𝒞 -> (∀ α ((t party (t (α -> () bool) α)) -> () α)))))))
(define (target-types e)
  (remove-duplicates (judgment-holds (⊢ ,Σ-check () ,e τ ()) τ)))

;; Independently translate the expected source type, including nested arrows.
(define (pure-type τ)
  (match τ
    [`(,domain -> ,range) `(,(pure-type domain) -> () ,(pure-type range))]
    [`(t ,left ,right) `(t ,(pure-type left) ,(pure-type right))]
    [(or 'num 'bool 'unit) τ]))

(module+ test
  (define cases
    (list
     (list (term 7) (term num))
     (list (term (if true 1 2)) (term num))
     (list (term (t 1 true)) (term (t num bool)))
     (list (term ((λ x num (add x 1)) 2)) (term num))
     (list (term (λ x num (add x 1))) (term (num -> num)))
     (list (term (mon k l j (flat (λ x num (pos? x))) 7)) (term num))
     (list (term (mon k l j (flat (λ x num (pos? x))) -1)) (term num))
     (list (term (mon k l j (t (flat (λ x num (pos? x)))
                               (flat (λ b bool b))) (t 1 true))) (term (t num bool)))
     (list (term ((mon k l j ((flat (λ x num (pos? x))) ->
                              (flat (λ y num (gt y 0))))
                       (λ x num (add x 1))) 3)) (term num))
     (list (term ((mon k l j ((flat (λ b bool b)) ->
                              (flat (λ n num (zero? n))))
                       (λ b bool (if b 0 1))) false)) (term num))
     (list (term (mon k l j ((flat (λ n num (pos? n))) ->
                             (flat (λ b bool b)))
                      (λ n num (gt n 0)))) (term (num -> bool)))
     (list (term ((mon k l j ((flat (λ x num (pos? x))) ->i y
                              (flat (λ r num (gt r y))))
                       (λ x num (add x 1))) 3)) (term num))
     (list (term ((mon k l j ((flat (λ x num (pos? x))) ->i y
                              (flat (λ r num (eq r (add y y)))))
                       (λ x num (mul x 2))) 4)) (term num))
     (list (term (mon k l j ((flat (λ b bool true)) ->i b
                             (flat (λ r bool (or b r))))
                      (λ b bool b))) (term (bool -> bool)))
     (list (term (mon outer peer site (flat (λ x num true))
                      (mon inner peer site (flat (λ x num true)) 7))) (term num))))
  (for ([case (in-list cases)])
    (match-define (list source expected-source) case)
    (check-equal? (judgment-holds (deep:compile () ,source C:τ E:e) C:τ)
                  (list expected-source) (format "source type: ~s" source))
    (define compiled (term (deep:run-compiler ,source)))
    (check-equal? (target-types compiled) (list (pure-type expected-source))
                  (format "deep whole program (pure translated type): ~s" source))))
