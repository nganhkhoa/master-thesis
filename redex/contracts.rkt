#lang racket

(provide (all-defined-out))

(require redex/reduction-semantics)

(require "base.rkt")

(define-extended-language Contracts Base
  (κ ::= (flat e) (κ -> κ) (κ ->i x κ) (t κ κ))

  (e ::= ....
         ;; surface
         (mon k l j κ e)
         ;; dynamic
         (check k j e v)
         (blame k j))

  (v ::= ....
         ;; dynamic
         (guard k l j κ v))

  (E ::= ....
         (mon k l j κ E)
         (check k j E v))

  (k l j ::= variable-not-otherwise-mentioned)

  #:binding-forms (κ ->i x κ #:refers-to x))

(define ->contracts
  (extend-reduction-relation ->base Contracts
    [==> (check k j true v) v
         CHECK-TRUE]
    [==> (check k j false v) (blame k j)
         CHECK-FALSE]

    [==> (mon k l j (flat e) v)
         (check k j (e v) v)
         MON-FLAT]

    [==> (mon k l j (t κ_1 κ_2) (t v_1 v_2))
         (t (mon k l j κ_1 v_1) (mon k l j κ_2 v_2))
         MON-TUPLE]

    [==> (mon k l j κ v) (guard k l j κ v)
         (side-condition (not (redex-match? Contracts (flat e) (term κ))))
         (side-condition (not (redex-match? Contracts (t κ_1 κ_2) (term κ))))
         MON-GUARD]

    [==> ((guard k l j (κ_1 -> κ_2) v_1) v_2)
         (mon k l j κ_2 (v_1 (mon l k j κ_1 v_2)))
         GUARD-FUNC]

    [==> ((guard k l j (κ_1 ->i x κ_2) v_1) v_2)
         (mon k l j (substitute κ_2 x (mon l j j κ_1 v_2)) (v_1 (mon l k j κ_1 v_2)))
         GUARD-DEP]

    [==> (injl (guard k l j (t κ_1 κ_2) (t v_1 v_2)))
         (guard k l j κ_1 v_1)
         GUARD-INJ-LEFT]

    [==> (injl (guard k l j (t κ_1 κ_2) (t v_1 v_2)))
         (guard k l j κ_2 v_2)
         GUARD-INJ-RIGHT]

    with
    [(--> (in-hole E before) (in-hole E after))
     (==> before after)]))

;; The base relation already closes all rules over evaluation contexts.
;; Retain the historical name as an alias, without closing a second time.
(define ->contracts* ->contracts)

;; Experimental: (hijack e) marks a sub-expression whose compiled contract
;; checks should be run under a user-supplied handler instead of the default
;; one. Kept as a separate language so Contracts (and its figures) are unchanged.
;; In the source semantics hijack is the identity: the source language has no
;; notion of handlers, so it still blames.
(define-extended-language ContractsHijack Contracts
  (e ::= ....
         (hijack e))
  (E ::= ....
         (hijack E)))

(define ->contracts-hijack
  (extend-reduction-relation ->contracts ContractsHijack
    [==> (hijack v) v
         HIJACK-VALUE]

    [==> (hijack (blame k j)) (blame k j)
         HIJACK-BLAME]

    with
    [(--> (in-hole E before) (in-hole E after))
     (==> before after)]))

(module+ test
  ;; Contracts inherits Base's nonrecursive expression grammar.
  (test-equal (redex-match? Contracts e (term (μ x num x))) #f)
  (test-match Contracts e (term (λ x num true)))
  (test-match Contracts κ (term (flat (λ x num true))))
  (test-match Contracts
              (mon k l j (flat e) v)
              (term (mon k l j (flat (λ x num true)) 2)))

  (test-match Contracts e (term (blame k j)))

  (test-match Contracts e
    (term (mon k l j
               ((flat (λ x num true)) -> (flat (λ x num false)))
               (λ x num (add x 1)))))

  (test-->> ->contracts*
    (term ((mon k l j
                ((flat (λ x num true)) -> (flat (λ x num false)))
                (λ x num (add x 1)))
           10))
    (term (blame k j)))

  (test-->> ->contracts*
    (term ((mon k l j
                ((flat (λ x num true)) ->i y (flat (λ x num (zero? (sub x y)))))
                (λ x num (add x 1)))
           10))
    (term (blame k j)))

  (test-->> ->contracts-hijack
    (term (add (hijack (mon k l j (flat (λ x num true)) 1)) 2))
    (term 3))

  (test-->> ->contracts-hijack
    (term (hijack (mon k l j (flat (λ x num false)) 1)))
    (term (blame k j)))

  #;(let [(traces (dynamic-require 'redex/gui 'traces))
        (reduction-steps-cutoff (dynamic-require 'redex/gui 'reduction-steps-cutoff))]
    (reduction-steps-cutoff 100)
    (traces ->contracts*
            (term (mon k l j (flat (λ x num true)) 2)))

    (traces ->contracts* (term ((mon k l j
                ((flat (λ x num true)) -> (flat (λ x num false)))
                (λ x num (add x 1)))
           10))))
)
