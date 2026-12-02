#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/curryst:0.6.0": rule, prooftree, rule-set

#import "/proofs/setup.typ": *
#import "/utils.typ": *
#import "/models/language.typ": *

#show: no-ref
#show: great-theorems-init

#let theorem = appendix-theorem
#let lemma = appendix-lemma

#let tc(t) = $#t^*$
#let hc = $effs(heffcheck)$
#let wrap(tau, e, m) = $apply(kw("wrap")_(#m) [#tau], (lambda \_ : unit. #e))$
#let wrapd = $kw("wrap")_d$
#let wraps = $kw("wrap")_s$

= #langc to #lange Translation Type Preservation

== Definitions

@type-conversion shows the type conversion operator $tc(dot.op)$ during compilation. The rule inserts $heffcheck$ to function types, recursively. Abusing the syntax to environment $Gamma$ where variables' type are converted.

#figure(
  block(width: 100%)[
  #rect(stroke: 0.5pt, inset: 5pt)[
    $tc(dot.op) : langc tau -> lange tau$
  ]

  #grid(
    columns: (1fr, auto, 1fr),
    column-gutter: 1em,
    row-gutter: 1.2em,
    align: (right, left, left),

    [$tc(numt)$], [$=$], [$numt$],
    [$tc(boolt)$], [$=$], [$boolt$],
    [$tc(unit)$], [$=$], [$unit$],
    [$tc(tuple(tau_1,tau_2))$], [$=$], [$tuple(tc(tau_1),tc(tau_2))$],
    [$tc((tau_1 -> tau_2))$], [$=$], [$teff(tc(tau_1),hc,tc(tau_2))$],
  )

  #v(2em)

  #rect(stroke: 0.5pt, inset: 5pt)[
    $tc(dot.op) : langc Gamma -> lange Gamma$
  ]
  #grid(
    columns: (1fr, auto, 1fr),
    column-gutter: 1em,
    row-gutter: 1.2em,
    align: (right, left, left),

    [$tc((x_1 : tau_1, ..., x_n : tau_n))$], [$=$], [$x_1 : tc(tau_1), ..., x_n : tc(tau_n)$],
  )
  #v(1em)
  ],
  caption: [Type conversion],
) <type-conversion>

== Compilers Type Preservation


#proof(of: <compiler-type-ts>)[

By induction on structure of $compile(type(Gamma,e,tau),e')$.

- Case $e = x$, $e = n$, $e = b$, $e = unit$

  #derivation((
    ($e' = e$, "Given"),
    ($type(tc(Gamma), e', tc(tau), type: "val")$, [#rn("T-E-Var"), #rn("T-Num"), #rn("T-Bool"), #rn("T-Unit")]),
    ($type(tc(Gamma), e', tc(tau), eff: hc)$, rn("T-E-Val")),
  ))

- Case #prooftree(rule(
    $compile(type(Gamma\, x : tau_1, e, tau_2), e'')$,
    $compile(type(Gamma, lambda x : tau_1. e, tau_1 -> tau_2), lambda x : tc(tau_1). e'')$,
  ))

  #derivation((
    ($type(tc(Gamma)\, x : tc(tau_1), e'', tc(tau_2), eff: hc)$, "I.H."),
    ($type(tc(Gamma), lambda x : tc(tau_1). e'', teff(tc(tau_1),hc,tc(tau_2)), type: "val")$, rn("T-E-Abs")),
    ($type(tc(Gamma), lambda x : tc(tau_1). e'', tc((tau_1 -> tau_2)), type: "val")$, [Type compilation $tc(dot.op)$]),
    ($type(tc(Gamma), lambda x : tc(tau_1). e'', tc((tau_1 -> tau_2)), eff: hc)$, rn("T-E-Val")),
  ))

- Case #prooftree(rule(
    $compile(type(Gamma, e_1, tau_1 -> tau_2), e'_1)$,
    $compile(type(Gamma, e_2, tau_1), e'_2)$,
    $compile(type(Gamma, apply(e_1,e_2), tau_2), apply(e'_1,e'_2))$,
  ))

  #derivation((
    ($type(tc(Gamma), e'_1, teff(tc(tau_1),hc,tc(tau_2)), eff: hc)$, "I.H."),
    ($type(tc(Gamma), e'_2, tc(tau_1), eff: hc)$, "I.H."),
    ($type(tc(Gamma), apply(e'_1,e'_2), tc(tau_2), eff: hc)$, rn("T-E-App")),
  ))

  The effect on the arrow and the effect of the premises are both $hc$.

- Case $mu x : tau. e$, $tuple(e_1,e_2)$, $injl(e)$, $injr(e)$, $ife(e_1,e_2,e_3)$, $o(e_1,...,e_n)$

  #derivation((
    ([$type(tc(Gamma), e'_i, tc(tau_i), eff: hc)$ for every sub-expression], "I.H."),
    ($type(tc(Gamma), e', tc(tau), eff: hc)$, [lifted rule of #langb]),
  ))

  For $mu x : tau. e$, the binder is $x : tc(tau)$, and the I.H. is used under $tc(Gamma)\, x : tc(tau)$.

- Case #prooftree(rule(
    $compile(type(Gamma,e_3,tau -> boolt), e_5)$,
    $compile(type(Gamma,e_4,tau), e_6)$,
    $z in.not "dom"(Gamma) union "fv"(e_5)$,
    $compile(type(Gamma,mon(k,l,j,flat(e_3),e_4),tau), apply(perform(effcheck, tau: tc(tau)), tuple(k, tuple((lambda^hc z : tc(tau). apply(e_5,z)), e_6))))$,
  ))

  #derivation((
    ($type(tc(Gamma), e_5, teff(tc(tau),hc,boolt), eff: hc)$, "I.H."),
    ($type(tc(Gamma), e_6, tc(tau), eff: hc)$, "I.H."),
    ($type(tc(Gamma)\, z : tc(tau), apply(e_5,z), boolt, eff: hc)$, [Weakening and #rn("T-E-App")]),
    ($type(tc(Gamma), lambda^hc z : tc(tau). apply(e_5,z), teff(tc(tau),hc,boolt), type: "val")$, rn("T-E-Abs")),
    ($type(tc(Gamma), lambda^hc z : tc(tau). apply(e_5,z), teff(tc(tau),hc,boolt), eff: hc)$, rn("T-E-Val")),
    ($type(tc(Gamma), apply(perform(effcheck, tau: tc(tau)), tuple(k, tuple((lambda^hc z : tc(tau). apply(e_5,z)), e_6))), tc(tau), eff: hc)$, [@compiler-type-ts-perform]),
  ))

  This is the only rule that introduces $heffcheck$.

  Here $z$ is fresh for $Gamma$ and $e_5$. The predicate expression occurs in the lambda body, so it contributes to the latent effect and is not evaluated while the operation argument is built.

- Case #prooftree(rule(
    $compile(type(Gamma,e_1,tau_1 -> tau_2), e_2)$,
    $compile(type(Gamma,
        lambda f : tau_1 -> tau_2. lambda x : tau_1. mon(k,l,j,kappa_2,apply(f, mon(l,k,j,kappa_1,x))),
        (tau_1 -> tau_2) -> (tau_1 -> tau_2)),
      e_3)$,
    $compile(type(Gamma,mon(k,l,j,kappa_1->kappa_2,e_1),tau_1 -> tau_2),apply(e_3, e_2))$,
  ))

  #derivation((
    ($type(tc(Gamma), e_2, tc((tau_1 -> tau_2)), eff: hc)$, "I.H."),
    ($type(tc(Gamma), e_3, tc(((tau_1 -> tau_2) -> (tau_1 -> tau_2))), eff: hc)$, "I.H."),
    ($type(tc(Gamma), e_3, teff(tc((tau_1 -> tau_2)),hc,tc((tau_1 -> tau_2))), eff: hc)$, [def. of $tc(dot.op)$]),
    ($type(tc(Gamma), apply(e_3,e_2), tc((tau_1 -> tau_2)), eff: hc)$, rn("T-E-App")),
  ))

- Case #prooftree(rule(
    $compile(type(Gamma,e_1,tau_1 -> tau_2), e_2)$,
    $compile(type(Gamma, e_w, (tau_1 -> tau_2) -> (tau_1 -> tau_2)), e_3)$,
    $compile(type(Gamma,mon(k,l,j,dep(kappa_1, lambda y. kappa_2),e_1),tau_1 -> tau_2),apply(e_3, e_2))$,
  ))

  where $e_w = lambda f : tau_1 -> tau_2. lambda x : tau_1. mon(k,l,j,kappa_2[y:=mon(l,j,j,kappa_1,x)],apply(f, mon(l,k,j,kappa_1,x)))$

  #derivation((
    ($type(tc(Gamma), e_2, tc((tau_1 -> tau_2)), eff: hc)$, "I.H."),
    ($type(tc(Gamma), e_3, teff(tc((tau_1 -> tau_2)),hc,tc((tau_1 -> tau_2))), eff: hc)$, [I.H., def. of $tc(dot.op)$]),
    ($type(tc(Gamma), apply(e_3,e_2), tc((tau_1 -> tau_2)), eff: hc)$, rn("T-E-App")),
  ))

  The dependency $y$ is replaced in the source by the indy monitor $mon(l,j,j,kappa_1,x) : tau_1$, so the I.H. on $e_w$ already covers $kappa_2$ in the context $Gamma, f : tau_1 -> tau_2, x : tau_1$.

- Case #prooftree(rule(
    $x in.not "dom"(Gamma)$,
    $compile(type(Gamma\,x:tuple(tau_1,tau_2),mon(k,l,j,kappa_1,injl(x)),tau_1), e_1)$,
    $compile(type(Gamma\,x:tuple(tau_1,tau_2),mon(k,l,j,kappa_2,injr(x)),tau_2), e_2)$,
    $compile(type(Gamma,e,tuple(tau_1,tau_2)),e_3)$,
    $compile(type(Gamma,mon(k,l,j,tuple(kappa_1,kappa_2),e),tuple(tau_1,tau_2)), apply((lambda x : tc(tuple(tau_1,tau_2)). tuple(e_1,e_2)),e_3))$,
  ))

  #derivation((
    ($type(tc(Gamma)\, x : tc(tuple(tau_1,tau_2)), e_1, tc(tau_1), eff: hc)$, "I.H."),
    ($type(tc(Gamma)\, x : tc(tuple(tau_1,tau_2)), e_2, tc(tau_2), eff: hc)$, "I.H."),
    ($type(tc(Gamma)\, x : tc(tuple(tau_1,tau_2)), tuple(e_1,e_2), tc(tuple(tau_1,tau_2)), eff: hc)$, rn("T-Tuple")),
    ($type(tc(Gamma), lambda x : tc(tuple(tau_1,tau_2)). tuple(e_1,e_2), teff(tc(tuple(tau_1,tau_2)),hc,tc(tuple(tau_1,tau_2))), type: "val")$, rn("T-E-Abs")),
    ($type(tc(Gamma), lambda x : tc(tuple(tau_1,tau_2)). tuple(e_1,e_2), teff(tc(tuple(tau_1,tau_2)),hc,tc(tuple(tau_1,tau_2))), eff: hc)$, rn("T-E-Val")),
    ($type(tc(Gamma), e_3, tc(tuple(tau_1,tau_2)), eff: hc)$, "I.H."),
    ($type(tc(Gamma), apply((lambda x. tuple(e_1,e_2)),e_3), tc(tuple(tau_1,tau_2)), eff: hc)$, rn("T-E-App")),
  ))
]

#proof(of: <compiler-type-ts-in-place>)[
  By induction on $compile(type(Gamma,e,tau),e',m:l)$, similarly to
  @compiler-type-ts, without type conversion and with the empty effect
  $mteff$. The flat contract case is as follows.

  - Case $e = mon(k,l,j,flat(e_1),e_2)$

    Let $p = lambda z : tau. apply(e_3,z)$, where $z$ is fresh for $Gamma$ and $e_3$. Let $Delta = Gamma\,l:blab\,e:teff(alpha,mteff,boolt)\,v:alpha\,k:teff(alpha,mteff,tau)$.

    #derivation((
      ($type(Delta,apply(e,v),boolt,eff:mteff)$, rn("T-E-App")),
      ($type(Delta,apply(k,v),tau,eff:mteff)$, rn("T-E-App")),
      ($type(Delta,eblame(l),tau,eff:mteff)$, rn("T-E-Error")),
      ($type(Delta,ife(apply(e,v),apply(k,v),eblame(l)),tau,eff:mteff)$, rn("T-If")),
      ($type(Gamma,h1(effcheck),forall alpha. teff(tuple(blab,tuple(teff(alpha,mteff,boolt),alpha)),mteff,teff((teff(alpha,mteff,tau)),mteff,tau)),type:"val")$, [#rn("T-E-Abs"), #rn("T-E-TAbs")]),
      ($type(Gamma,(d : h1),tau,type:"ops",eff:heffcheck | mteff)$, rn("T-E-Ops-Deep")),
    ))

    #derivation((
      ($type(Gamma,e_3,teff(tau,mteff,boolt),eff:mteff)$, [I.H.]),
      ($type(Gamma,e_4,tau,eff:mteff)$, [I.H.]),
      ($type(Gamma\,z:tau,apply(e_3,z),boolt,eff:mteff)$, [Weakening and #rn("T-E-App")]),
      ($type(Gamma,p,teff(tau,mteff,boolt),type:"val")$, rn("T-E-Abs")),
      ($type(Gamma,perform(effcheck,tau:tau,eff:mteff),teff(tuple(blab,tuple(teff(tau,mteff,boolt),tau)),hc,tau),type:"val")$, rn("T-E-Perform")),
    ))

    #prooftree(rule(
      $type(Gamma,p,teff(tau,mteff,boolt),eff:hc)$,
      $type(Gamma,e_4,tau,eff:hc)$,
      $type(Gamma,apply(perform(effcheck,tau:tau,eff:mteff),tuple(k,tuple(p,e_4))),tau,eff:hc)$,
    ))

    Given these premises,

    #derivation((
      ($type(Gamma,perform(effcheck,tau:tau,eff:mteff),teff(tuple(blab,tuple(teff(tau,mteff,boolt),tau)),hc,tau),eff:hc)$, rn("T-E-Val")),
      ($type(Gamma,k,blab,eff:hc)$, rn("T-E-Label")),
      ($type(Gamma,p,teff(tau,mteff,boolt),eff:hc)$, [Given]),
      ($type(Gamma,e_4,tau,eff:hc)$, [Given]),
      ($type(Gamma,tuple(p,e_4),tuple(teff(tau,mteff,boolt),tau),eff:hc)$, rn("T-Tuple")),
      ($type(Gamma,tuple(k,tuple(p,e_4)),tuple(blab,tuple(teff(tau,mteff,boolt),tau)),eff:hc)$, rn("T-Tuple")),
      ($type(Gamma,apply(perform(effcheck,tau:tau,eff:mteff),tuple(k,tuple(p,e_4))),tau,eff:hc)$, rn("T-E-App")),
      ($type(Gamma,handle(h1,apply(perform(effcheck,tau:tau,eff:mteff),tuple(k,tuple(p,e_4))),m:d,eff:mteff),tau,eff:mteff)$, rn("T-E-Handle")),
    ))

]

#lemma(title: "Perform Type")[

  If $effcheck : forall alpha. tuple(blab,tuple(teff(alpha,hc,boolt),alpha)) -> alpha in Sigma(heffcheck)$, $type(Gamma, e_1, teff(tau,hc,boolt), eff: hc)$, and $type(Gamma, e_2, tau, eff: hc)$ then

  $type(Gamma, apply(perform(effcheck, tau: tau, eff: mteff), tuple(k, tuple(e_1, e_2))), tau, eff: hc)$.
] <compiler-type-ts-perform>

#proof(of: <compiler-type-ts-perform>)[
  #derivation((
    ($type(Gamma, perform(effcheck, tau: tau, eff: mteff), teff(tuple(blab, tuple(teff(tau,hc,boolt), tau)), hc, tau), type: "val")$,
      [#rn("T-E-Perform"), $alpha := tau, epsilon := mteff$]),
    ($type(Gamma, perform(effcheck, tau: tau, eff: mteff), teff(tuple(blab, tuple(teff(tau,hc,boolt), tau)), hc, tau), eff: hc)$,
      rn("T-E-Val")),
    ($type(Gamma, k, blab, eff: hc)$, rn("T-E-Label")),
    ($type(Gamma, e_1, teff(tau,hc,boolt), eff: hc)$, "Given"),
    ($type(Gamma, e_2, tau, eff: hc)$, "Given"),
    ($type(Gamma, tuple(e_1, e_2), tuple(teff(tau,hc,boolt), tau), eff: hc)$, rn("T-Tuple")),
    ($type(Gamma, tuple(k, tuple(e_1, e_2)), tuple(blab, tuple(teff(tau,hc,boolt), tau)), eff: hc)$, rn("T-Tuple")),
    ($type(Gamma, apply(perform(effcheck, tau: tau, eff: mteff), tuple(k, tuple(e_1, e_2))), tau, eff: hc)$, rn("T-E-App")),
  ))
]

== Translation #rn("T1") Type Equivalence

#proof(of: <t1-type-preservation>)[
  This result cannot yet be concluded from @compiler-type-ts-in-place: as
  discussed there, the in-place compiler theorem is not established for the
  stated shallow handler and empty effect. The signature stated here also uses
  an empty predicate effect rather than the $hc$ required by that compiler.
]

== Translation #rn("T2") Type Equivalence

The deep handler wrapper from the compiler equivalence proof removes $heffcheck$ from the effect row. For reference, here's the wrapper used in #T2:

$
wrapd = & mu w : forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha). Lambda alpha. lambda f : teff(unit,hc,alpha). apply(handler(h_w, m: d), f) \
h_w = & {effcheck -> Lambda beta. lambda tuple(l,tuple(e,v)). lambda k : teff(beta,mteff,alpha). ife(apply(w[boolt], (lambda \_ : unit. apply(e,v))),apply(k,v),eblame(l))}
$

Note that $h_w$ signature matches $Sigma(heffcheck)$ if we replace $alpha$ with $beta$.

#proof(of: <t2-type-preservation>)[
  #derivation((
    ($type(dot.op,e',tc(tau),eff: hc)$, [@compiler-type-ts]),
    ($type(dot.op, lambda \_ : unit. e', teff(unit,hc,tc(tau)), type: "val")$, rn("T-E-Abs")),
    ($type(dot.op, wrapd [tc(tau)], teff((teff(unit,hc,tc(tau))),mteff,tc(tau)), eff: mteff)$, [@compiler-type-ts-wrap, #rn("T-E-Tapp")]),
    ($type(dot.op, wrap(tc(tau),e',d), tc(tau), eff: mteff)$, rn("T-E-App")),
  ))
]


#lemma(title: [Type of #wrapd])[

  $type(dot.op, wrapd, forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$
] <compiler-type-ts-wrap>

#proof(of: <compiler-type-ts-wrap>)[

  Assume contexts $Gamma_w = w : forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha)$.

  And $Delta = Gamma_w, l : blab, e : teff(beta,hc,boolt), v : beta, k : teff(beta,mteff,alpha)$.

  #derivation((
    ($type(Delta, apply(e,v), boolt, eff: hc)$, rn("T-E-App")),
    ($type(Delta, lambda \_ : unit. apply(e,v), teff(unit,hc,boolt), type: "val")$, rn("T-E-Abs")),
    ($type(Delta, w[boolt], teff((teff(unit,hc,boolt)),mteff,boolt), eff: mteff)$, rn("T-E-Tapp")),
    ($type(Delta, apply(w[boolt], (lambda \_ : unit. apply(e,v))), boolt, eff: mteff)$, rn("T-E-App")),
    ($type(Delta, apply(k,v), alpha, eff: mteff)$, rn("T-E-App")),
    ($type(Delta, eblame(l), alpha, eff: mteff)$, rn("T-E-Error")),
    ($type(Delta, ife(apply(w[boolt], (lambda \_ : unit. apply(e,v))),apply(k,v),eblame(l)), alpha, eff: mteff)$, rn("T-If")),
    ($type(Gamma_w, h_w(effcheck), forall beta. teff(tuple(blab, tuple(teff(beta,hc,boolt), beta)),mteff,(teff((teff(beta,mteff,alpha)),mteff,alpha))), type: "val")$,
      [#rn("T-E-Abs"), #rn("T-E-TAbs")]),
    ($type(Gamma_w, h_w, alpha, type: "ops", eff: effs(heffcheck | mteff))$,
      rn("T-E-Ops")),
    ($type(Gamma_w, handler(h_w, m: d), teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-E-Handler")),
    ($type(Gamma_w\, f : teff(unit,hc,alpha), apply(handler(h_w, m: d), f), alpha, eff: mteff)$, rn("T-E-App")),
    ($type(Gamma_w, lambda f : teff(unit,hc,alpha). apply(handler(h_w, m: d), f), teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-E-Abs")),
    ($type(Gamma_w, Lambda alpha. lambda f. apply(handler(h_w, m: d), f), forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-E-TAbs")),
    ($type(dot.op, wrapd, forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-Fix")),
  ))
]

== Translation #rn("T3") Type Equivalence

#let hcheck = $kw("H")$

$
wraps = & Lambda alpha. med lambda f: unit -> alpha. apply(hcheck, f) \
hcheck = & mu h. handler({effcheck -> lambda tuple(l,tuple(e,v)). lambda k. apply(h,(lambda \_. ife(apply(e,v),apply(k,v),eblame(l))))}, m: s)
$

Note that $h_w$ signature matches $Sigma(heffcheck)$ if we replace $alpha$ with $beta$.

#proof(of: <t3-type-safety>)[
  #derivation((
    ($type(dot.op,e',tc(tau),eff: hc)$, [@compiler-type-ts]),
    ($type(dot.op, lambda \_ : unit. e', teff(unit,hc,tc(tau)), type: "val")$, rn("T-E-Abs")),
    ($type(dot.op, wraps [tc(tau)], teff((teff(unit,hc,tc(tau))),mteff,tc(tau)), eff: mteff)$, [@compiler-type-ts-wrap-shallow, #rn("T-E-Tapp")]),
    ($type(dot.op, wrap(tc(tau),e',s), tc(tau), eff: mteff)$, rn("T-E-App")),
  ))
]


#lemma(title: [Type of #wraps])[

  $type(dot.op, wrap_s, forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$
] <compiler-type-ts-wrap-shallow>

#proof(of: <compiler-type-ts-wrap-shallow>)[

  Assume $Gamma_w = h : forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha)$.

  #derivation((
    ($type(Gamma_w, hcheck, forall beta. teff(tuple(blab, tuple(teff(beta,hc,boolt), beta)),mteff,(teff((teff(beta,mteff,alpha)),mteff,alpha))), type: "val")$, [#rn("T-E-Abs"), #rn("T-E-TAbs")]),
    ($type(Gamma_w, hcheck, alpha, type: "ops", eff: effs(heffcheck | mteff))$, rn("T-E-Ops")),
    ($type(Gamma_w, handler(hcheck, m: s), teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-E-Handler")),
    ($type(Gamma_w, lambda f : teff(unit,hc,alpha). apply(handler(hcheck, m: s), f), teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-E-Abs")),
    ($type(dot.op, Lambda alpha. lambda f. apply(handler(hcheck, m: s), f), forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-E-TAbs")),
    ($type(dot.op, wrap_s, forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha), type: "val")$, rn("T-Fix")),
  ))
]
