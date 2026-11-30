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

We model three languages: #langb, #langc, #lange, and two compiler variants, one using in-place handlers and the other using a whole-program handler. To model the compiler, we create a Redex union language of #langc and #lange, and define a judgement `(compile C:Γ C:x C:τ E:x)` where `C:` belongs to #langc and `E:` belongs to #lange, and the input output model is `(compile I I O O)`. The interesting compilation rules are displayed in @redex-compiler-non-local. @redex-compiler-local shows the in-place-handler compiler variant where all rules are kept except for the flat compilation rule accompanied by a handler. The whole-program compiler inserts the contract-checking effect $heffcheck$. This is represented in Redex by defining a `genericeff` and used in terms `lambda`, `perform` in the compilation rules. For the #rn("T2") and #rn("T3") translations, wrappers must be applied. The Redex wrapper for #rn("T2") is in @redex-deep-compiler-wrapper, and the wrapper for #rn("T3") is in @redex-shallow-compiler-wrapper.

#figure(caption: "Compiler for a whole-program handler")[
```racket
[(compile C:Γ C:e_1 (C:τ -> bool) E:e_1)
 (compile C:Γ C:e_2 C:τ E:e_2)
 ------------------------------------------------------- "C-Mon-Flat"
 (compile C:Γ (mon C:k C:l C:j (flat C:e_1) C:e_2) C:τ
          ((perform genericeff 𝒞 C:τ) (t E:e_1 E:e_2)))]

[(compile C:Γ C:e (C:τ_1 -> C:τ_2) E:e_compiled)
 (where (C:x C:x_1) ,(variables-not-in (term (C:Γ C:e)) '(x x_1)))
 (compile C:Γ
          (λ C:x_1 (C:τ_1 -> C:τ_2) (λ C:x C:τ_1
              (mon C:k C:l C:j C:κ_2 (C:x_1 (mon C:l C:k C:j C:κ_1 C:x)))))
          ((C:τ_1 -> C:τ_2) -> (C:τ_1 -> C:τ_2))
          E:e_4)
 -------------------------------------------------------------------------- "C-Mon-Func"
 (compile C:Γ
          (mon C:k C:l C:j (C:κ_1 -> C:κ_2) C:e)
          (C:τ_1 -> C:τ_2)
          (E:e_4 E:e_compiled))]

[(compile C:Γ C:e (C:τ_1 -> C:τ_2) E:e_compiled)
 (where (C:x C:x_1)
       ,(variables-not-in (term (C:Γ C:e C:κ_1 C:κ_2 C:x_arg)) '(x x_1)))
 (compile C:Γ
          (λ C:x_1 (C:τ_1 -> C:τ_2) (λ C:x C:τ_1 ((λ C:x_arg C:τ_1
                 (mon C:k C:l C:j C:κ_2
                      (C:x_1 (mon C:l C:k C:j C:κ_1 C:x))))
               (mon C:l C:j C:j C:κ_1 C:x))))
          ((C:τ_1 -> C:τ_2) -> (C:τ_1 -> C:τ_2))
          E:e_4)
 ------------------------------------------------------------------------ "C-Mon-Dep"
 (compile C:Γ
          (mon C:k C:l C:j (C:κ_1 ->i C:x_arg C:κ_2) C:e)
          (C:τ_1 -> C:τ_2)
          (E:e_4 E:e_compiled))]
```
]<redex-compiler-non-local>

#figure(caption: "Compiler with in-place handlers")[
```racket
[(compile C:Γ C:e_1 (C:τ -> bool) E:e_1)
 (compile C:Γ C:e_2 C:τ E:e_2)
 ----------------------------------------------------- "C-Mon-Flat"
 (compile C:Γ (mon C:k C:l C:j (flat C:e_1) C:e_2) C:τ
          ((s-handler (𝒞)
             ((𝒞
               (Λ β (λ (𝒞) x β (λ (𝒞) k β
                 (if ((injl x) (injr x))
                     (k (injr x))
                     (error (injl x)))))))))
           (λ (𝒞) ignored unit
             ((perform (𝒞) 𝒞 C:τ) (t E:e_1 E:e_2)))))]
```
] <redex-compiler-local>


#figure(caption: [Redex #rn("T2") wrapper])[
```racket
(define-term h-check
  ((effcheck
     (Λ α (λ genericeff x α (λ genericeff k α
       (if ((w bool) (λ genericeff _ unit ((injl x) (injr x))))
           (k (injr x))
           (error (injl x)))))))))

(define-term wrap
  (μ w unit (Λ α (λ genericeff f unit ((d-handler genericeff h-check) f)))))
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


