#lang racket

;; Compare source contracts with all four translations: global deep, local
;; shallow, local deep, and global shallow. Local translations run directly,
;; without an outer wrapper; global translations install an outer handler.
(require rackunit redex/reduction-semantics
         "contracts.rkt"
         "effects.rkt"
         (prefix-in outside: "compiler-deep.rkt")
         (prefix-in local: "compiler-local-shallow.rkt")
         (prefix-in local-deep: "compiler-local-deep.rkt")
         (prefix-in shallow: "compiler-shallow.rkt"))

(define (contains? pred t)
  (or (pred t) (and (list? t) (ormap (λ (x) (contains? pred x)) t))))
(define (first-order? v)
  (match v
    [(? number?) #t] ['true #t] ['false #t] ['unit #t]
    [`(t ,a ,b) (and (first-order? a) (first-order? b))]
    [_ #f]))
(define (observe result)
  (match result
    [(list e)
     (cond [(or (match e [`(blame ,_) #t] [_ #f])
                 (contains? (λ (x) (match x [`(blame ,_ ,_) #t] [_ #f])) e)) 'blame]
           [(first-order? e) e]
           [else 'procedure])]
    [_ (list 'unexpected result)]))
(define (source-observation p)
  (observe (apply-reduction-relation* ->contracts p)))
(define (outside-observation p) (observe (outside:compile-and-run p)))

;; The local compiler puts a handler around every `perform` it emits.  Unlike
;; the outer/deep and shallow variants, its target program is evaluated as-is.
(define (local-direct-result p)
  (define compiled (term (local:run-compiler ,p)))
  (apply-reduction-relation* ->effects compiled))
(define (local-observation p) (observe (local-direct-result p)))
(define (local-deep-observation p)
  (observe (local-deep:compile-and-run/local-pure-deep p)))
(define (shallow-observation p) (observe (shallow:compile-and-run p)))

(module+ test
  (define-syntax-rule (all-five p expected)
    (let ([source (source-observation (term p))]
          [outside (outside-observation (term p))]
          [local (local-observation (term p))]
          [local-deep (local-deep-observation (term p))]
          [shallow (shallow-observation (term p))])
      (check-equal? source (term expected) (format "source: ~s" 'p))
      (check-equal? outside source (format "outer/deep handler: ~s" 'p))
      (check-equal? local source (format "local shallow handler, run directly: ~s" 'p))
      (check-equal? local-deep source (format "local deep handler, run directly: ~s" 'p))
      ;; The shallow continuation is bare, but the recursive clause reinstalls
      ;; the handler around the conditional and its resumed continuation.
      (check-equal? shallow source (format "shallow handler: ~s" 'p))))

  ;; The handler around the whole conditional also covers the resumed
  ;; continuation, so subsequent checks are handled rather than left stuck.
  (check-equal?
   (shallow-observation
    (term (add (mon k l j (flat (λ x num true)) 2)
               (mon k l j (flat (λ x num true)) 3))))
   5)
  (check-equal?
   (shallow-observation
    (term (add (mon k l j (flat (λ x num true)) 2)
               (mon k l j (flat (λ x num false)) 3))))
   'blame)

  ;; A predicate can itself perform a check. Test successful nesting, inner
  ;; blame, and outer blame after a successful nested check. The following
  ;; monitor in the continuation also ensures reinstallation persists.
  (all-five (add (mon outer client site
                      (flat (λ x num (mon inner client site
                                          (flat (λ b bool true)) true))) 2)
                 (mon later client site (flat (λ x num true)) 3)) 5)
  (all-five (mon outer client site
                 (flat (λ x num (mon inner client site
                                     (flat (λ b bool false)) true))) 2) blame)
  (all-five (mon outer client site
                 (flat (λ x num (mon inner client site
                                     (flat (λ b bool true)) false))) 2) blame)

  ;; Flat contracts.
  (all-five (mon k l j (flat (λ x num true)) 7) 7)
  (all-five (mon k l j (flat (λ x num false)) 7) blame)
  (all-five (mon k l j (flat (λ x num (zero? x))) 0) 0)
  (all-five (mon k l j (flat (λ x num (zero? x))) 1) blame)
  (all-five (add (mon k l j (flat (λ x num true)) 2) 3) 5)
  (all-five (add (mon k l j (flat (λ x num false)) 2) 3) blame)
  (all-five (if (mon k l j (flat (λ x bool true)) true) 1 2) 1)
  (all-five (if (mon k l j (flat (λ x bool false)) true) 1 2) blame)

  ;; Function contracts: range and domain, success and blame.
  (all-five ((mon k l j ((flat (λ x num true)) -> (flat (λ r num true)))
                    (λ x num (add x 1))) 10) 11)
  (all-five ((mon k l j ((flat (λ x num true)) -> (flat (λ r num false)))
                    (λ x num (add x 1))) 10) blame)
  (all-five ((mon k l j ((flat (λ x num (pos? x))) -> (flat (λ r num true)))
                    (λ x num (add x 1))) 5) 6)
  (all-five ((mon k l j ((flat (λ x num (pos? x))) -> (flat (λ r num true)))
                    (λ x num (add x 1))) -5) blame)

  ;; Curried and higher-order ranges.
  (all-five (((mon k l j
                    ((flat (λ x num true)) ->
                     ((flat (λ y num true)) -> (flat (λ r num (gt r 0)))))
                    (λ a num (λ b num (add a b)))) 1) 2) 3)
  (all-five (((mon k l j
                    ((flat (λ x num true)) ->
                     ((flat (λ y num true)) -> (flat (λ r num (gt r 0)))))
                    (λ a num (λ b num (add a b)))) 1) -5) blame)

  ;; Dependent contracts.
  (all-five ((mon k l j ((flat (λ x num true)) ->i y
                           (flat (λ r num (eq (sub r y) 1))))
                    (λ x num (add x 1))) 10) 11)
  (all-five ((mon k l j ((flat (λ x num true)) ->i y
                           (flat (λ r num (zero? (sub r y)))))
                    (λ x num (add x 1))) 10) blame)
  (all-five ((mon k l j ((flat (λ x num (pos? x))) ->i y
                           (flat (λ r num (gt r y))))
                    (λ x num (add x 1))) 3) 4)
  (all-five ((mon k l j ((flat (λ x num (pos? x))) ->i y
                           (flat (λ r num (gt r y))))
                    (λ x num (add x 1))) -3) blame)
  (all-five ((mon k l j ((flat (λ x num true)) ->i x
                           (flat (λ r num (gt r x))))
                    (λ x num (mul x 2))) 5) 10)
  (all-five ((mon k l j ((flat (λ x num true)) ->i x
                           (flat (λ r num (gt r x))))
                    (λ x num (mul x 2))) -5) blame)
  (all-five (((mon k l j
                    ((flat (λ x num true)) ->i y
                     ((flat (λ z num true)) -> (flat (λ r num (gt r y)))))
                    (λ a num (λ b num (add a b)))) 1) 2) 3)
  (all-five (((mon k l j
                    ((flat (λ x num true)) ->i y
                     ((flat (λ z num true)) -> (flat (λ r num (gt r y)))))
                    (λ a num (λ b num (add a b)))) 1) -2) blame))
