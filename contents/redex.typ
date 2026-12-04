#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/codly:2.0.0" as codly
#import "@preview/codly-languages:0.1.1": *

#import "/models/language.typ": *
#import "/proofs/setup.typ": appendix-theorem, appendix-lemma, proof, rn
#import "/utils.typ": load-bib, no-ref

#show raw.where(block: true): codly.new
#show: codly.theme("github-light", block: (text: (size: 7pt)))

#show: no-ref

= Executable Formal Models in Redex <chapter-redex>

In this chapter, we turn the formal models for the translations into executable Redex models. These Redex models can run tests which consolidate our claim beyond formal proofs.

First, language #langb is defined using `(define-language Base [snip])`, and was extended into #langc by `(define-extended-language Contracts Base [snip])`, and #lange by `(define-extended-language Effects Base [snip])`.



Effects has an effect signature mapping $Sigma$, defined by mapping from effect names to lists of operations and their signatures. Effects and operations are names, and effect lists $epsilon$ are lists of effect names. The language uses effect lists and effect signature mappings, as well as finding operations in a handler. All finding operations are provided as metafunctions, for use in typing judgments or reduction. Effects represents a blame label as a `party` value and a failed check as `(blame e)`. Its checking judgment accepts blame at any expected result type, provided its argument has type `party`. @redex-effect-language lists selective definitions of Effects.

#figure(caption: [Redex Effect language selective definitions])[
```redex
(define-extended-language Effects Base
  (τ ::= ... party ...)
  (e ::= ... (blame e))
  (v ::= ... (party p) ...)
  (p ::= string)
  (Σ ::= ((effect : (op -> τ) ...) ...))
  (op ::= variable-not-otherwise-mentioned)
  (effect ::= variable-not-otherwise-mentioned)
  (ε ::= (effect ...))
  ...
)


(define-judgment-form Effects
  #:mode (⊢ I I I O I)
  #:contract (⊢ Σ Γ e τ ε)

  [(⊢_check Σ Γ e party ε)
   ------------------------------ "T-Check-Blame"
   (⊢_check Σ Γ (blame e) τ ε)]

  ...
)
```
] <redex-effect-language>


Next, we define the type-directed compiler(s). However, a Redex judgment can only work with a single language. To work around this, a union language `CompilerLanguage` is defined using `(define-union-language CompilerLanguage (C: Contracts) (E: Effects))`. In `CompilerLanguage`, referencing terms in `Contracts` is possible by prefixing `C:` and referencing terms in `Effects` is possible by prefixing `E:`. The type-directed compiler is defined as a judgment `(compile C:Γ C:x C:τ E:x)` with the mode as `(compile I I O O)`.

```redex
(define-judgment-form CompilerName
  #:mode (compile I I O O)
  #:contract (compile C:Γ C:e C:τ E:e)
  [snip])
```

The compiler is modeled following the "homomorphic", or recursive, approach. We show the rules for compiling monitors, which are the focus of this dissertation. In the no-handler compiler, translated function types and lambda annotations include the effect row `(con)`. Following the formal model, the definition of `con` is provided to the effect signature mapping $Sigma$ as:

```racket
;; in-place handler
(define Σ-check
  (term ((con : (𝒞 -> (∀ α ((t party (t (α -> () bool) α)) -> () α)))))))

;; no-handler
(define Σ-check
  (term ((con : (𝒞 -> (∀ α ((t party (t (α -> (con) bool) α)) -> () α)))))))

;; judgement holds uses Σ-check
(judgment-holds (⊢ ,Σ-check () ,e τ ()) τ)
```

`con` represents the contract checking effect name $heffcheck$ and `𝒞` represents the operation name $effcheck$. The effect is annotated depending on the in-place or no-handler compiler.

The operation payload is `(t (party p) (t predicate value))`, corresponding to a blame label paired with a predicate and its protected value. For the whole-program compilers, the checking signature used by the tests is:

@redex-compiler-non-local lists the monitor rules from the no-handler compiler. The flat rule converts the source party `C:k` to a string, wraps it in a target `party` value, and passes it with the compiled predicate and value to `𝒞`. The function and dependent rules generate fresh variables. The dependent rule substitutes a monitored argument into the range contract.

@redex-compiler-local shows the in-place compiler's flat-monitor rule. It installs a shallow handler directly around the operation. The handler extracts the party, predicate, and value from the payload. A successful check resumes with the value, while a failed check produces `(blame ...)`.

The whole-program translations instead use the deep and shallow wrappers shown in @redex-deep-compiler-wrapper and @redex-shallow-compiler-wrapper, respectively. They are defined closely following the formal model in @chapter-compiler.

#figure(caption: "No-handler compiler selective rules")[
```racket
[(compile C:Γ C:e_1 (C:τ -> bool) E:e_1)
 (compile C:Γ C:e_2 C:τ E:e_2)
 (where E:p ,(symbol->string (term C:k)))
 (where E:τ (translate-type C:τ))
 ----------------------------------------------------- "C-Mon-Flat"
 (compile C:Γ (mon C:k C:l C:j (flat C:e_1) C:e_2) C:τ
          ((perform () 𝒞 E:τ) (t (party E:p) (t E:e_1 E:e_2))))]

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
          (E:e_4 E:e_compiled))]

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
```
]<redex-compiler-non-local>

#figure(caption: "In-place compiler selective rules")[
```racket
[(compile C:Γ C:e_1 (C:τ -> bool) E:e_1)
 (compile C:Γ C:e_2 C:τ E:e_2)
 (where E:p ,(symbol->string (term C:k)))
 (where E:τ (translate-type C:τ))
 (where (E:x_payload E:x_k E:α)
        ,(variables-not-in (term (C:Γ C:e_1 C:e_2 E:e_1 E:e_2 E:τ))
                           '(payload k β)))
 ----------------------------------------------------- "C-Mon-Flat"
 (compile C:Γ (mon C:k C:l C:j (flat C:e_1) C:e_2) C:τ
          (d-handle ()
            ((𝒞
              (Λ E:α
                (λ () E:x_payload (t party (t (E:α -> () bool) E:α))
                  (λ () E:x_k (E:α -> () E:τ)
                    (if ((injl (injr E:x_payload)) (injr (injr E:x_payload)))
                        (E:x_k (injr (injr E:x_payload)))
                        (blame (injl E:x_payload))))))))
            ((perform () 𝒞 E:τ) (t (party E:p) (t E:e_1 E:e_2)))))]
```
] <redex-compiler-local>


#figure(caption: [Redex #rn("T2") wrapper])[
```racket
(define-term effcheck 𝒞)

(define-term h-check
  ((effcheck
     (Λ α (λ () x (t party (t (α -> (con) bool) α))
       (λ () k (α -> () β)
         (if ((w bool) (λ (con) ignored unit ((injl (injr x)) (injr (injr x)))))
             (k (injr (injr x)))
             (blame (injl x)))))))))

(define-term wrap
  (μ w (∀ β ((unit -> (con) β) -> () β))
    (Λ β (λ () f (unit -> (con) β) ((d-handler () h-check) f)))))
```
] <redex-deep-compiler-wrapper>

#figure(caption: [Redex #rn("T3") wrapper])[
```racket
(define-term effcheck 𝒞)

(define-term h-check
  ((effcheck
     (Λ α (λ () x (t party (t (α -> (con) bool) α))
       (λ () k (α -> (con) β)
         (h (λ (con) _ unit
           (if ((injl (injr x)) (injr (injr x)))
               (k (injr (injr x)))
               (blame (injl x)))))))))))

(define-term H-check
  (μ h ((unit -> (con) β) -> () β) (s-handler () h-check)))

(define-term wrap
  (Λ β (λ () f (unit -> (con) β) (H-check f))))
```
] <redex-shallow-compiler-wrapper>


