// MS thesis defense slides.
// Build from the repository root: typst compile --root . slide/main.typ
#import "nu-theme.typ": *
#import "@preview/touying:0.6.1": pause, utils
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge
#import "@preview/simplebnf:0.1.2": *
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "/models/language.typ": *

#show: nu-theme.with(
  config-common(new-section-slide-fn: nu-section-slide),
  config-info(
    title: [An Exploration of \ Contract Checking as Effect],
    short-title: [An Exploration of Contract Checking as Effect],
    // subtitle: [Master of Science Thesis Defense],
    author: [Anh Khoa Nguyen],
    date: [December 4th, 2026],
    institution: [Northwestern University],
  ),
)

#let hc = $effs(heffcheck)$
#let wrapd = $kw("wrap")_d$
#let wraps = $kw("wrap")_s$
#let hcheck = $kw("H")$
#let code(body) = block(
  width: 100%, inset: 0.7em, radius: 4pt, fill: luma(246), stroke: 0.5pt + luma(200), body,
)
#let rulebox(body) = align(center, block(inset: 0.4em, body))

#nu-title-slide(
  extra: [Advisor: Christos Dimoulas · Committee member: Robby Findler],
)

== Table of contents

// Point to the first numbered slide after each section divider. Touying's
// logical slide counter ignores overlay pages.
#context {
  let sections = (<motivation>, <languages>, <compilers>, <translations>, <implementation>, <conclusion>)
  table(
    columns: (1fr, auto),
    inset: (x: 0.7em, y: 0.48em),
    stroke: (x: none, y: 0.5pt + nu-purple-30),
    ..sections.map(section => {
      let heading = query(section).first()
      let number = utils.slide-counter.at(heading.location()).first() + 1
      (link(heading.location(), heading.body), link(heading.location(), str(number)))
    }).flatten(),
  )
}

// ---------------------------------------------------------------------------
= I. Motivation and thesis <motivation>

== An example program

A function that receives a number and returns a string.

#code[```
compute(input) {
  return format(input)
}
```]

- What may `input` be? What will `compute` give back?

#pause

- The signature restricts the input to numbers and the result to strings.

#note[Types are a *specification*: a description of the behavior we want.]

== Properties beyond the signature

#code[```
compute(input: number) -> string
```]

What if we want more?

- `input` must be between `0` and `100`.
- The result must be at most `10` characters long.
- The result must contain only letters.
- ...

These examples require more information than this type signature provides.

== Programmers write assertions

#code[```
compute(input: number) -> string {
  if (input not in range) { error }    // check the input

  result = format(input)

  if (result not valid) { error }      // check the result
  return result
}
```]

- Checking code is mixed with the real work.
- When a check fails, *who* is at fault?

== Eiffel and Design by Contract

#grid(
  columns: (1fr, 2.2fr),
  gutter: 1.5em,
  [
    #image("images/bertrand-meyer.jpg", height: 62%)
    #text(size: 0.55em, fill: nu-gray)[Bertrand Meyer \ #link("https://commons.wikimedia.org/wiki/File:Bertrand_Meyer_recent.jpg")[Photo by Fuchsias] · #link("https://creativecommons.org/licenses/by-sa/4.0/")[CC BY-SA 4.0] · resized]
  ],
  [
    - Late 1980s: Bertrand Meyer designs the *Eiffel* language #cite(<meyer1992eiffel>).
    - Eiffel introduces *contracts* and the *Design by Contract* method.
    - Entry and exit assertions move out of the body.
    - They become a function's *preconditions* and *postconditions*.
  ],
)

== Assertions become contracts

#align(center, diagram(
  spacing: (2.5em, 1.2em),
  node-stroke: 1pt + nu-purple-30,
  node-corner-radius: 4pt,
  node((0, 0), [*precondition*], stroke: none),
  node((0, 1), raw("compute(input: number) -> string { ... }"), fill: luma(246), inset: 0.7em),
  node((0, 2), [*postcondition*], stroke: none),
  node((2, 0), [#text(fill: contract-color)[input in range]], fill: nu-purple-10, inset: 0.6em),
  node((2, 2), [#text(fill: contract-color)[result is valid]], fill: nu-purple-10, inset: 0.6em),
  edge((0, 0), (2, 0), "-|>", stroke: 1.5pt + nu-purple, label: [contract]),
  edge((0, 2), (2, 2), "-|>", stroke: 1.5pt + nu-purple, label: [contract], label-side: right),
))

A failed contract stops the program and reports *blame*, identifying the responsible party.

== Contracts for higher-order functions

#cite(<robert2002contracts>, form: "prose") define contracts for *higher-order* functions, including functions that take other functions as arguments.

#code[```
precondition:
  compute_func -> precondition:  input in range
               -> postcondition: result is valid
process(compute_func: number -> string) { ... }
```]

- The contract on `process` describes the function it receives.
- The argument and result checks run each time the supplied function is called.

== A contract on a function argument

#align(center, scale(75%, reflow: true, diagram(
  spacing: (2.6em, 1.8em),
  node-stroke: 1pt + nu-purple,
  node-corner-radius: 5pt,
  node-inset: 0.65em,
  node((0, 1), [*Caller* \ supplies a function], fill: nu-purple-10),
  node((2.5, 1), [*process* \ `process(compute_func)`], fill: nu-purple-10),
  node((5, 1), [*compute_func* \ `number -> string`], fill: white),
  node((5, 0), [*Precondition* \ input in range], fill: nu-purple-10),
  node((5, 2), [*Postcondition* \ result is valid], fill: nu-purple-10),
  edge((0, 1), (2.5, 1), "-|>", label: [`compute_func`]),
  edge((2.5, 1), (5, 1), "-|>", label: [calls]),
  edge((5, 0), (5, 1), "-|>"),
  edge((5, 1), (5, 2), "-|>"),
)))

#note[The function passed to `process` carries its own input and result obligations.]

== Two functions meet the same contract

Suppose `process` passes an integer from 0 to 9 and expects a three-character string.

#code[```
compute1(input: number) -> string { return "ID" + input }
compute2(input: number) -> string { return "[" + input + "]" }

process(compute1)   // meets the contract
process(compute2)   // meets the contract
```]

On input `7`, they return `"ID7"` and `"[7]"`.

On input `10`, they return `"ID10"` and `"[10]"`. Contract on `compute_func` fails and blames `process`.

// == Following the higher-order contract

// #align(center, scale(65%, reflow: true, diagram(
//   spacing: (2.6em, 2.1em),
//   node-stroke: 1pt + nu-purple,
//   node-corner-radius: 5pt,
//   node-inset: 0.55em,
//   node((0, 1), [*process* \ calls `compute_func(7)`], fill: nu-purple-10),
//   node((2, 1), [*Input contract* \ `0 ≤ input ≤ 9`], fill: white),
//   node((4, 0), [*compute1* \ returns `"ID7"`], fill: nu-purple-10),
//   node((4, 2), [*compute2* \ returns `"[7]"`], fill: nu-purple-10),
//   node((6, 1), [*Result contract* \ three characters], fill: white),
//   edge((0, 1), (2, 1), "-|>", label: [`7`]),
//   edge((2, 1), (4, 0), "-|>"),
//   edge((2, 1), (4, 2), "-|>"),
//   edge((4, 0), (6, 1), "-|>"),
//   edge((4, 2), (6, 1), "-|>"),
// )))

// #note[`process` supplies either function. Each call checks the input before the function runs and the result afterward.]

== Hypothesis · Checking is an effect

#align(center, scale(82%, reflow: true, diagram(
  spacing: (2.35em, 1.7em),
  node-stroke: 1pt + nu-purple,
  node-corner-radius: 5pt,
  node-inset: 0.55em,
  node((0, 0), [Program runs], fill: nu-purple-10),
  node((2, 0), [Program pauses \ at check], fill: nu-purple-10),
  node((5, 0), [Checking party \ evaluates predicate], fill: white),
  node((5, 1.5), [Program receives \ check result], fill: nu-purple-10),
  node((2, 1.5), [Pass \ Resume with value], fill: rgb("#e1f3ec"), stroke: 1pt + rgb("#009E73")),
  node((5, 2.85), [Fail \ Stop and report blame], fill: rgb("#fde8e1"), stroke: 1pt + effect-color),
  edge((0, 0), (2, 0), "-|>"),
  edge((2, 0), (5, 0), "-|>", label: small[value + contract]),
  edge((5, 0), (5, 1.5), "-|>"),
  edge((5, 1.5), (2, 1.5), "-|>"),
  edge((5, 1.5), (5, 2.85), "-|>"),
)))

// == A runtime verification perspective

// #align(center, scale(68%, reflow: true, diagram(
//   spacing: (2.35em, 1.7em),
//   node-stroke: 1pt + nu-purple,
//   node-corner-radius: 5pt,
//   node-inset: 0.55em,
//   node((0, 0), [Program runs], fill: nu-purple-10),
//   node((2, 0), [Program emits \ an event], fill: nu-purple-10),
//   node((5, 0), [Monitor compares trace \ to specification], fill: white),
//   node((5, 1.5), [Monitor produces \ a verdict], fill: nu-purple-10),
//   node((2, 1.5), [No violation \ Continue monitoring], fill: rgb("#e1f3ec"), stroke: 1pt + rgb("#009E73")),
//   node((5, 2.85), [Violation \ Report or react], fill: rgb("#fde8e1"), stroke: 1pt + effect-color),
//   edge((0, 0), (2, 0), "-|>"),
//   edge((2, 0), (5, 0), "-|>", label: small[execution event]),
//   edge((5, 0), (5, 1.5), "-|>"),
//   edge((5, 1.5), (2, 1.5), "-|>"),
//   edge((5, 1.5), (5, 2.85), "-|>"),
// )))

// #note[
//   Very similar. *Can contracts help implement such monitoring?*

//   If only we understanding the relationship between contracts and effects.
// ]

== How do we argue this formally?

- We need a formal model of effects: *effect handlers* #cite(<gordon2013handling>).
- A program *performs* an operation: a request.
- A *handler* answers it, and decides whether to resume the program.

#code[```
handler {
  ask() -> resume 42
} in 1 + ask()
// Result: 43
```]

#small[The handler answers `ask()` with `42`; `resume` continues the waiting computation `1 + ...`.]


// ---------------------------------------------------------------------------
== Thesis

#note[What is the relationship between *effect handlers* and *contracts*?]

#v(0.5em)
Two questions:
+ Can higher-order contracts be implemented with effects and handlers, with the same observable behavior?
+ How far can the handler move away from each check, toward one handler around the program?

#pause
#v(1em)
#block(
  width: 100%,
  inset: 1.2em,
  radius: 6pt,
  fill: nu-purple,
  text(fill: white, size: 0.95em)[
    _Higher-order contracts can be translated into effect operations and handlers while preserving observable semantics, with handlers placed at individual checks or moved toward whole-program handling through reinstallation._
  ],
)

// ---------------------------------------------------------------------------
= II. Formal languages <languages>

== Three languages

#align(center, diagram(
  spacing: (4em, 2.2em),
  node-stroke: 1pt + nu-purple,
  node-corner-radius: 5pt,
  node-inset: 0.7em,
  node((1, 0), [#langb \ #small[PCF]], fill: nu-purple-10),
  node((0, 1), [#langc \ #small[CPCF]]),
  node((2, 1), [#lange \ #small[System $F^epsilon$]]),
  edge((1, 0), (0, 1), "-|>", label: [\+ monitors, blame], label-side: right),
  edge((1, 0), (2, 1), "-|>", label: [\+ effect handlers]),
  edge((0, 1), (2, 1), "=>", stroke: 2pt + effect-color, label: [#T1, #T2, #T3], label-side: right),
))

- #langb follows PCF #cite(<gordon1977lcf>).
- #langc follows CPCF #cite(<christos2012complete>).
- #lange follows System $F^epsilon$ of #cite(<ningning2020effect>, form: "prose").
== #langb: syntax and reduction

#align(center, text(size: 0.7em, grid(
  columns: (auto, auto),
  gutter: 2em,
  bnf(
    Prod($tau$, { Or[$o | tau -> tau | tuple(tau,tau) | unit$][] }),
    Prod($o$, { Or[$numt | boolt$][] }),
    Prod($e$, {
      Or[$n | b | unit | tuple(e,e) | x$][]
      Or[$lambda x : tau . e$][]
      Or[$e + e | e - e | e and e | e or e$][]
      Or[$apply(e, e) | ife(e, e, e)$][]
      Or[$iszero(e) | injl(e) | injr(e)$][]
    }),
  ),
  bnf(
    Prod($v$, { Or[$n | b | unit | tuple(v,v) | lambda x : tau. e$][] }),
    Prod($E$, {
      Or[$square.stroked$][]
      Or[$E + e | v + E | ...$][]
      Or[$apply(E, e) | apply(v, E) | ife(E, e, e)$][]
      Or[$tuple(E, e) | tuple(v, E) | ...$][]
    }),
  ),
)))

#grid(
  columns: (1fr, auto),
  gutter: 1.5em,
  align: horizon,
  [#text(size: 0.8em, grid(
    columns: (auto, auto, auto, auto),
    column-gutter: 0.45em,
    row-gutter: 0.25em,
    align: (right, center, left, left),
    [$apply(lambda x. e, v)$], [$stepx$], [$e[x:=v]$], muted[S-App],
    [$ife(trueb, e_1, e_2)$], [$stepx$], [$e_1$], muted[S-If-True],
    [$ife(falseb, e_1, e_2)$], [$stepx$], [$e_2$], muted[S-If-False],
    [$injl(tuple(v_1,v_2))$], [$stepx$], [$v_1$], muted[S-Inj-Left],
    [$injr(tuple(v_1,v_2))$], [$stepx$], [$v_2$], muted[S-Inj-Right],
  ))],
  [#text(size: 0.8em)[#rulebox(prooftree(rule(name: [Step], $e_1 stepx e_2$, $E[e_1] step E[e_2]$)))]],
)

#small[$step1$ is the reflexive transitive closure of $step$.]

*Typing judgments:* $type(Gamma,e,tau)$

Under context $Gamma$, expression $e$ has type $tau$.


== #langb: type safety

#thm[Theorem 2.1 (1): Preservation][
  If $type(dot,e,tau)$ and $e step e'$, then $type(dot,e',tau)$.
]

#v(0.6em)
#thm[Theorem 2.1 (2): Progress][
  If $type(dot,e,tau)$, then $e$ is a value or $e step e'$ for some $e'$.
]

#note[A well-typed closed #langb program does not get stuck.]

== #langc: syntax

#align(center, text(size: 0.72em, grid(
  columns: (auto, auto),
  gutter: 2.5em,
  [
    *Surface syntax*
    #bnf(
      Prod($tau$, { Or[$...$][]; Or[$con(tau)$][] }),
      Prod($e$, { Or[$...$][]; Or[$mon(k,l,j,kappa,e)$][] }),
      Prod($kappa$, {
        Or[$flat(e)$][flat]
        Or[$kappa -> kappa$][function]
        Or[$dep(kappa, lambda x: tau. kappa)$][dependent]
      }),
    )
  ],
  [
    *Evaluation syntax*
    #bnf(
      Prod($e$, { Or[$...$][]; Or[$check(k,j,e,v)$][]; Or[$blame(k,j)$][] }),
      Prod($v$, { Or[$...$][]; Or[$guard(v,kappa,k,l,j)$][] }),
      Prod($E$, { Or[$...$][]; Or[$mon(k,l,j,kappa,E)$][]; Or[$check(k,j,E,v)$][] }),
    )
  ],
)))

$mon(k,l,j,kappa,e)$: a *monitor* checks $e$ against $kappa$.

Labels Parties: $k$ server (provides the value), $l$ client (uses it), $j$ contract owner.

== #langc: judgments and stepping

*Typing judgments:* $type(Gamma,e,tau)$ and $type(Gamma,kappa,con(tau))$

Under context $Gamma$, expression $e$ has type $tau$; contract $kappa$ protects values of type $tau$.

#v(0.6em)
#align(center, text(size: 0.8em, grid(
  columns: (auto, auto, auto), gutter: 1.3em,
  prooftree(rule(name: [Step-C-Base], $e_1 stepx e_2$, $e_1 cstepx e_2$)),
  prooftree(rule(name: [Step-C], $e_1 cstepx e_2$, $E[e_1] cstep E[e_2]$)),
  prooftree(rule(name: [Step-C-Blame], $E != square.stroked$, $E[blame(k,j)] cstep blame(k,j)$)),
)))

#small[$cstep1$ is the reflexive transitive closure of $cstep$.]

- $blame(k,j)$ stops the program execution.

== #langc: type safety

#thm[Theorem 2.2 (1): Preservation][
  If $type(dot,e,tau)$ and $e cstep e'$, then $type(dot,e',tau)$.
]

#v(0.6em)
#thm[Theorem 2.2 (2): Progress][
  If $type(dot,e,tau)$, then $e$ is a value, $e = blame(k,j)$, or $e cstep e'$ for some $e'$.
]

#note[A well-typed closed #langc program either blame or does not get stuck.]

== #langc: contract erasure

#let erase(e) = $"erase"(#e)$
Erasure removes monitors recursively, including their contracts:

$ erase(mon(k,l,j,kappa,e)) = erase(e) $

#thm[Theorem 2.3: Contract Erasure][
  If $e' = erase(e)$ and $e cstep1 b$, then $e' step1 b$.
]

#note[Contracts does not interfere with correct execution.]

== #langc: checking flat contracts

#align(center, grid(
  columns: (auto, auto, auto, auto),
  gutter: 1.1em,
  align: (right, center, left, left),
  [$mon(k,l,j,flat(e),v)$], [$cstepx$], [$check(k, j, apply(e, v), v)$], muted[Mon-Flat],
  [$check(k, j, trueb, v)$], [$cstepx$], [$v$], muted[Check-True],
  [$check(k, j, falseb, v)$], [$cstepx$], [$blame(k,j)$], muted[Check-False],
))

A flat check runs the predicate, then returns the value or blames $k$.

$check(k,j,e,v)$ abstract contract checking procedure $e$ on value $v$.

#note[
  If flat contract blames, it blames the `server` party (blames itself).
]

== #langc: higher-order contracts

#align(center, text(size: 0.85em, grid(
  columns: (auto, auto, auto),
  gutter: 0.9em,
  align: (right, center, left),
  [$mon(k,l,j,kappa,v)$], [$cstepx$], [$guard(v,kappa,k,l,j)$],
  [], [], align(right, [#small[where $kappa != flat(e)$] #h(1em) #muted[Mon-Guard]]),

  [$apply(guard(v_1,kappa_1 -> kappa_2,k,l,j),v_2)$], [$cstepx$],
  [$mon(k,l,j,kappa_2,apply(v_1, mon(l,k,j,kappa_1,v_2)))$],

  [], [], align(right, muted[Guard-Func]),

  [$apply(guard(v_1,dep(kappa_1, lambda x. kappa_2),k,l,j),v_2)$], [$cstepx$],
  [$mon(k,l,j, kappa_3, apply(v_1, mon(l,k,j,kappa_1,v_2)))$],
  [], [], align(right, [#small[where $kappa_3 = kappa_2[x:=mon(l,j,j,kappa_1,v_2)]$] #h(1em) #muted[Guard-Dep]]),
)))

- Guard is a value waiting for application.
- Applying the guard checks the *argument* with $kappa_1$, then the *result* with $kappa_2$.
- Application swaps blame labels for argument.
- Dependent contracts let the range contract use the argument.
  - If argument is base value, client is responsible $l$
  - If argument is function, contract is responsible $j$ to provide argument

== #lange: syntax

#align(center, text(size: 0.66em, grid(
  columns: (auto, auto),
  gutter: 2em,
  bnf(
    Prod($tau$, { Or[$... | alpha | teff(tau,epsilon,tau) | forall alpha^k. tau | #blab$][] }),
    Prod($m$, { Or[$d | s$][] }),
    Prod($e$, {
      Or[$...$][]
      Or[$lambda^epsilon x : tau. e | e[tau]$][]
      Or[$handle(h, e, eff:epsilon, m: m)$][]
      Or[$eblame(p)$][]
    }),
    Prod($E$, { Or[$... | E[tau] | handle(h, E, m: m, eff: epsilon)$][] }),
  ),
  bnf(
    Prod($v$, {
      Or[$... | lambda^epsilon x : tau. e | Lambda alpha^k. v$][]
      Or[$mu x : tau. v$][]
      Or[$handler(h, m: m, eff: epsilon)$][]
      Or[$perform(op, tau: tau, eff: epsilon)$][]
    }),
    Prod($h$, { Or[${op -> f, ..., }$][] }),
    Prod($f$, { Or[$Lambda alpha. lambda^epsilon x : tau_1. lambda^epsilon k : (teff(tau_2, epsilon, tau)). e$][] }),
  ),
)))

Function types $teff(tau_1, epsilon, tau_2)$ record the effects $epsilon$ a call may perform.

$mu x : tau. e$ is a value.

$handler(h,m:m)$ is a value, $handle(h,e,m:m)$ is an expression. Deep $d$ or Shallow $s$.

$perform(op,tau:tau)$ is a value.

$eblame(k)$ is added to simulate contracts blaming, $k$ is the error message.

== #lange: judgments and stepping

#let effctx = $Sigma ; Gamma$
*Typing judgment:* $type(effctx,e,tau,eff:epsilon)$

$Sigma$ is the global effect signature and $Gamma$ the variable context; $e$ has type $tau$ and effect $epsilon$. Because $Sigma$ is fixed, we omit it and write $type(Gamma,e,tau,eff:epsilon)$.

$mteff$ means no effect. And $tau_1 -> tau_2 eq.delta teff(tau_1,mteff,tau_2)$.

#v(0.6em)
#align(center, text(size: 0.8em, grid(
  columns: (auto, auto, auto), gutter: 1.3em,
  prooftree(rule(name: [Step-E-Base], $e_1 stepx e_2$, $e_1 estepx e_2$)),
  prooftree(rule(name: [Step-E], $e_1 estepx e_2$, $E[e_1] estep E[e_2]$)),
  prooftree(rule(name: [Step-E-Error], $E != square.stroked$, $E[eblame(p)] estep eblame(p)$)),
)))

#small[$estep1$ is the reflexive transitive closure of $estep$.]

- An error aborts the whole program, like $blame(k,j)$ in #langc.

== #lange: type safety

For a closed program with no unhandled effects:

#thm[Theorem 2.5: Preservation][
  If $type(dot,e,tau,eff:mteff)$ and $e estep e'$, then $type(dot,e',tau,eff:mteff)$.
]

#v(0.6em)
#thm[Theorem 2.4: Progress][
  If $type(dot,e,tau,eff:mteff)$, then $e$ is a value, $e = eblame(p)$, or $e estep e'$ for some $e'$.
]

#note[
  A well-typed closed #lange program either throw error or does not get stuck.
]

== #lange: recursive reduction

A recursive value $mu x : tau . v$ only replaces occurences of itself during application.

#text(size: 0.9em)[
  #rulebox(prooftree(rule(
    name: [Step-E-Fix],
    $tau = teff(tau_1, epsilon, tau_2)$,
    $apply((mu x : tau . v_1), v_2) estepx apply(v_1[x := mu x : tau . v_1], v_2)$,
  )))
  #v(0.8em)
  #rulebox(prooftree(rule(
    name: [Step-E-TApp-Fix],
    $tau_1 = forall alpha^k . tau_3$,
    $(mu x : tau_1 . v)[tau_2] estepx v[x := mu x : tau_1 . v][tau_2]$,
  )))
]

== #lange: handlers

#align(center, grid(
  columns: (auto, auto, auto, auto),
  gutter: 1.1em,
  align: (right, center, left, left),
  [$apply(handler(h, m: m, eff: epsilon), v)$], [$estepx$], [$handle(h, apply(v,unit), m: m, eff: epsilon)$], muted[Step-E-Handler],
  [$handle(h, v, m: m, eff: epsilon)$], [$estepx$], [$v$], muted[Step-E-Return],
))

- $handler(h,m:m)$ is a function: give it a thunk and it runs the thunk under $h$.
- Handle frame is removed if it contains a value.

== #lange: deep and shallow perform

#text(size: 0.9em)[
#rulebox(prooftree(rule(
  name: [Step-E-Perform-Deep],
  $op in.not bop(E) and (op -> f) in h$,
  $op : forall alpha. tau_1 -> tau_2 in Sigma(l)$,
  $k = lambda^epsilon x : tau_2[alpha:=tau] . ehandle(h, E[x], m: d, eff: epsilon)$,
  $ehandle(h, E[eapply(perform(op, tau: tau), v)], m: d, eff: epsilon) quad estepx quad apply(apply(f[tau], v), k)$,
)))
#v(0.4em)
#rulebox(prooftree(rule(
  name: [Step-E-Perform-Shallow],
  $op in.not bop(E) and (op -> f) in h$,
  $op : forall alpha. tau_1 -> tau_2 in Sigma(l)$,
  $k = lambda^effs(l,epsilon) x : tau_2[alpha:=tau] . E[x]$,
  $ehandle(h, E[eapply(perform(op, tau: tau), v)], m: s, eff: epsilon) quad estepx quad apply(apply(f[tau], v), k)$,
)))
]

- $op in.not bop(E)$: no closer handler in $E$ handles $op$.
- *Deep*: the continuation $k$ reinstalls the handler.
- *Shallow*: the handler is used once.

== Observable results

To compare a #langc program with its translation, we compare *results*:

$
r = b | blame(k,j) wide rel(r) = cases(
  b & "if" r = b,
  eblame(k) & "if" r = blame(k,j),
)
$

- A boolean result must stay the same boolean.
- A blame of party $k$ must become an error labelled $k$.

#note[
  *Observable semantics equivalence* means "$e cstep1 r$ implies $T(e) estep1 rel(r)$".

  For expression $e in langc$ and translation $T : langc e -> lange e$
]

// ---------------------------------------------------------------------------
= III. Two compilers <compilers>

== From monitors to effects

Step 1: Turn function and dependent contracts into flat ones

Following #cite(<robert2002contracts>). Recursively.

#text(size: 0.78em)[
$
mon(k,l,j,kappa_1 -> kappa_2,e) &eq.delta apply((lambda f. lambda x. mon(k,l,j,kappa_2, apply(f, mon(l,k,j,kappa_1,x)))), e) \
mon(k,l,j,dep(kappa_1, lambda y. kappa_2),e) &eq.delta apply((lambda f. lambda x. mon(k,l,j,kappa_2[y:=mon(l,j,j,kappa_1,x)], apply(f, mon(l,k,j,kappa_1,x)))), e)
$
]

Step 2: Turn each flat monitor into an effect invocation.

$
mon(k,l,j,flat(e_1),e_2) quad "becomes" quad apply(perform(effcheck), tuple(k,tuple(lambda x. apply(e_1,x),e_2)))
$

- One effect $heffcheck$ with one operation $effcheck$.
- The payload: blame label, predicate, protected value.
- Delay predicate $e_1$ with lambdas, so value $e_2$ is evaluated first.

== The checking effect and its handler

The handler mirrors the meaning of a flat monitor:

#text(size: 0.9em)[
$
mon(k,l,j,flat(e),v) &eq.delta ife(apply(e,v),v,blame(k,j)) \
h1 &= {effcheck -> lambda tuple(l,tuple(e,v)). lambda k. ife(apply(e,v),apply(k,v),eblame(l))}
$
]

- On success the handler *resumes* the program with $v$.
- On failure it raises an error with the blame label.
- *Where* to install $h1$?

== The in-place compiler

#thm[Judgment][
  $compile(type(Gamma,e,tau),e',m:l)$

  "under $Gamma$, $e in langc$ has type $tau$ and compiles to $e' in lange$, with a handler at every check."
]

- *Type-directed*: compilation follows the typing derivation.
- *Homomorphic*: "recursively" over $e in langc$.
- Uses *deep* handlers.

== In-place compiler: flat contracts

#text(size: 0.9em)[
#rulebox(prooftree(rule(
  name: [Compile-InPlace-Flat],
  $compile(type(Gamma,e_1,tau -> boolt), e_3,m:l)$,
  $compile(type(Gamma,e_2,tau), e_4,m:l)$,
  $x in.not "dom"(Gamma) union "fv"(e_3)$,
  $h1 = {effcheck -> Lambda alpha. lambda tuple(l,tuple(e,v)). lambda k. ife(apply(e,v),apply(k,v),eblame(l))}$,
  $e_5 = handle(h1, apply(perform(effcheck, tau: tau), tuple(k, tuple(lambda x : tau. apply(e_3,x), e_4))), m:d)$,
  $compile(type(Gamma,mon(k,l,j,flat(e_1),e_2),tau), e_5, m:l)$,
)))
]

- Each flat check becomes a perform, wrapped *right there* in its own handler#footnote("Handle expression is used for formal proof, interchangable with handler expression.").
- The effect is raised and handled in the same place, so nothing escapes.
- Handler is *deep*.

== In-place compiler: function and dependent contracts

#text(size: 0.85em)[
#rulebox(prooftree(rule(
  name: [Compile-InPlace-Func],
  $f,x in.not "dom"(Gamma)$,
  $compile(type(Gamma,e_1,tau_1 -> tau_2), e_2,m:l)$,
  $e_w = lambda f : tau_1 -> tau_2. lambda x : tau_1. mon(k,l,j,kappa_2,apply(f, mon(l,k,j,kappa_1,x)))$,
  $compile(type(Gamma, e_w, (tau_1 -> tau_2) -> (tau_1 -> tau_2)), e_3, m:l)$,
  $compile(type(Gamma,mon(k,l,j,kappa_1->kappa_2,e_1),tau_1 -> tau_2),apply(e_3, e_2), m:l)$,
)))
#v(0.3em)
#rulebox(prooftree(rule(
  name: [Compile-InPlace-Dep],
  $f,x in.not "dom"(Gamma) union {y} union "fv"(kappa_1,kappa_2)$,
  $compile(type(Gamma,e_1,tau_1 -> tau_2), e_2, m:l)$,
  $e_w = lambda f : tau_1 -> tau_2. lambda x : tau_1. mon(k,l,j,kappa_2[y:=mon(l,j,j,kappa_1,x)],apply(f, mon(l,k,j,kappa_1,x)))$,
  $compile(type(Gamma,e_w,(tau_1 -> tau_2) -> (tau_1 -> tau_2)), e_3, m:l)$,
  $compile(type(Gamma,mon(k,l,j,dep(kappa_1, lambda y. kappa_2),e_1),tau_1 -> tau_2),apply(e_3, e_2), m:l)$,
)))
]

- Build the wrapper $e_w$ from the decomposition, then compile it again.
- Recursion stops at flat contracts.

== In-place compiler: type preservation

#thm[Theorem 3.1 (In-Place Compiler Type Preservation)][
  If $compile(type(Gamma,e,tau),e',m:l)$, then $type(Gamma,e',tau,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$
]

- The output performs *no* unhandled effects: $mteff$.
- Every perform sits directly under its own handler.
- Function types stay the same: $tau_1 -> tau_2 eq.delta teff(tau_1,mteff,tau_2)$.

== The no-handler compiler

#thm[Judgment][
  $compile(type(Gamma,e,tau),e')$

  "Under context $Gamma$, $e in langc$ has type $tau$ and compiles to $e' in lange$ *without installing handlers*."
]

- Same as the in-place compiler, but flat checks only perform.
- Where to install a handler for $effcheck$?
- Every function may now perform $heffcheck$, so types change. Which one?
- Define type conversion#footnote([$Gamma^*$ recursively applies to type of bindings]) operator $dot^*$:

$
(tau_1 -> tau_2)^* eq.delta teff(tau_1^*, hc, tau_2^*)
$

== No-handler compiler: interesting rules

#text(size: 0.95em)[
#rulebox(prooftree(rule(
  name: [Compile-NoH-Flat],
  $compile(type(Gamma,e_1,tau -> boolt), e_3)$,
  $compile(type(Gamma,e_2,tau), e_4)$,
  $x in.not "dom"(Gamma) union "fv"(e_3)$,
  $e_5 = apply(perform(effcheck, tau: tau^*), tuple(k, tuple(lambda^hc x : tau^*. apply(e_3,x), e_4)))$,
  $compile(type(Gamma,mon(k,l,j,flat(e_1),e_2),tau), e_5)$,
)))
#v(0.6em)
#rulebox(prooftree(rule(
  name: [Compile-NoH-Lambda],
  $compile(type(Gamma\,x:tau_1,e,tau_2),e')$,
  $compile(type(Gamma,lambda x : tau_1 . e, tau_1 -> tau_2), lambda^hc x: tau_1^*. e')$,
)))
]

- Flat checks perform, with no handler around them.
- Every lambda declares that it may perform $heffcheck$.
- Function and dependent rules mirror the in-place compiler (with type conversion).

== No-handler compiler: type preservation

#thm[Theorem 3.5 (No-Handler Compiler Type Preservation)][
  If $compile(type(Gamma,e,tau),e')$, then $type(Gamma^*,e',tau^*,eff:hc)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,hc,boolt),alpha)) -> alpha in Sigma(heffcheck)$
]

- Types are preserved *up to conversion* $dot^*$.
- The compiled expression may perform $heffcheck$: not a well-typed closed program.
- The predicate may itself perform checks, so its type carries $hc$ too.

// ---------------------------------------------------------------------------
= IV. Three translations <translations>

== Translation #T1: in-place handlers

#thm[Definition][
  $T1(e) = e' quad "where" compile(type(dot,e,tau),e',m:l)$
]

#thm[Theorem 3.3 (T1 Type Preservation)][
  If $type(dot,e,tau)$ and $T1(e) = e'$, then $type(dot,e',tau,eff:mteff)$.
]

#thm[Theorem 3.4 (T1 Observable Semantics Equivalence)][
  If $T1(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
]

// == Moving the handler out: what goes wrong

// Idea: compile without handlers, then put #h1 (deep) around the whole program.

// #text(size: 0.85em)[
// $
// apply(mon(k,l,j,dep(flat(e_1), lambda y. flat(e_2)), f), 42) quad "with" e_2 = lambda x. x > y
// $
// ]

// - The range check runs *inside* the handler clause for $effcheck$.
// - The range predicate mentions $y$, which is itself a monitored argument.
// - Checking it performs $effcheck$ again, but the handler is now inside the continuation $k$.

// #text(size: 0.85em)[
// $
// ife(84 > (apply(perform(effcheck, tau: numt), tuple(l, tuple(lambda w. apply(⟦e_1⟧,w), 42)))), apply((lambda x. handle(h1, x, m: d)),84),eblame(k))
// $
// ]

// #note[Fix: *reinstall* the handler around the predicate.]

== Moving the handler out: case analysis

#let cb(e) = $⟦#e⟧$
#text(size: 0.75em)[
  $cb(e)$ means the no-handler compilation of $e$, ignoring context $Gamma$ and type $tau$.

  Let $e_1 = lambda x. trueb$, $e_2 = lambda x. x > y$, $f = lambda x. x+x$.

  $e_1' = lambda w. apply(cb(e_1),w)$, $e_2' = lambda z. apply(cb(e_2),z)$.

  $"Perform"(ell,e,v) = apply(perform(effcheck,tau:numt),tuple(ell,tuple(e,v)))$

  $"source" = apply(mon(k,l,j,dep(flat(e_1),lambda y. flat(e_2)),f),42)$

  $"target" = apply(apply((lambda g. lambda x_1. "Perform"(k, e_2'[y := "Perform"(l,e_1',x_1)], apply(g,"Perform"(l,e_1',x_1)))),cb(f)),42)$

  $compile(type(dot,"source",numt),"target")$ \
  $type(dot,"target",numt,eff:hc)$
]

== Moving the handler out: case analysis, continue

#let cb(e) = $⟦#e⟧$
#text(size: 0.65em)[
  $cb(e)$ means the no-handler compilation of $e$, ignoring context $Gamma$ and type $tau$.

  Let $e_1 = lambda x. trueb$, $e_2 = lambda x. x > y$, $f = lambda x. x+x$.

  $e_1' = lambda w. apply(cb(e_1),w)$, $e_2' = lambda z. apply(cb(e_2),z)$.

  $"Perform"(ell,e,v) = apply(perform(effcheck,tau:numt),tuple(ell,tuple(e,v)))$

  $
    &handle(h1,"target",m:d) \
    &quad = handle(h1, apply(apply((lambda g. lambda x_1. "Perform"(k,e_2'[y := "Perform"(l,e_1',x_1)],apply(g,"Perform"(l,e_1',x_1)))),cb(f)),42),m:d) \
    &quad estep1 handle(h1, "Perform"(k,e_2'[y := "Perform"(l,e_1',42)],apply(cb(f),"Perform"(l,e_1',42))), m:d) \
    &quad estep1 handle(h1, "Perform"(k,e_2'[y := "Perform"(l,e_1',42)],apply(cb(f),42)), m:d) \
    &quad estep1 handle(h1, "Perform"(k,e_2'[y := "Perform"(l,e_1',42)],84), m:d) \
    &quad estep1 ife(apply((e_2'[y := "Perform"(l,e_1',42)]),84), apply((lambda x. handle(h1,x,m:d)),84), eblame(k)) \
    &quad estep1 ife(84 > "Perform"(l,e_1',42), apply((lambda x. handle(h1,x,m:d)),84), eblame(k))
  $
]

#pause

#note[Fix: *reinstall* handler at predicate application]

== #T2 · Whole-program deep handling

#text(size: 0.82em)[
$
T2(e) &= apply(wrapd[tau^*], (lambda \_ : unit. e')) quad "where" compile(type(dot,e,tau),e') \
wrapd &= mu w : forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha). Lambda alpha. lambda f : teff(unit,hc,alpha). apply(handler(h2, m: d), f) \
h2 &= {effcheck -> Lambda beta. lambda tuple(l,tuple(e,v)). lambda k. ife(apply(w[boolt], (lambda \_ : unit. apply(e,v))),apply(k,v),eblame(l))}
$
]

- $wrapd$ is *recursive*: the handler calls the wrapper again around the predicate.
- *Polymorphic*: the predicate returns $boolt$, the program returns $tau^*$.
- The deep continuation reinstalls the handler for the rest of the program.

== Translation #T2: theorems

#thm[Theorem 3.7 (T2 Type Preservation)][
  If $type(dot,e,tau)$ and $T2(e) = e'$, then $type(dot,e',tau^*,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,hc,boolt),alpha)) -> alpha in Sigma(heffcheck)$
]

#thm[Theorem 3.8 (T2 Observable Semantics Equivalence)][
  If $T2(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
]

== Shallow handlers: case analysis

#let cb(e) = $⟦#e⟧$
#text(size: 0.67em)[
  $cb(e)$ means the no-handler compilation of $e$, ignoring context $Gamma$ and type $tau$.

  $p = lambda x : boolt. trueb$

  $q = lambda z : boolt. ife(mon(k,l,j,flat(p),trueb),mon(k,l,j,flat(p),trueb),falseb)$.

  $e_1' = lambda x. apply(cb(p),x)$, $e_2' = lambda z. apply(cb(q),z)$.

  $"Perform"(ell,e,v) = apply(perform(effcheck,tau:boolt),tuple(ell,tuple(e,v)))$

  $"source" = mon(k,l,j,flat(q),trueb)$

  $"target" = "Perform"(k,e_2',trueb)$

  $compile(type(dot,"source",boolt),"target")$

  $type(dot,"target",boolt,eff:hc)$

  With a predicate-only *shallow* handler:
  $
    H_p = mu h. handler({effcheck -> lambda tuple(ell,tuple(e,v)). lambda k. ife(apply(h,(lambda \_. apply(e,v))),apply(k,v),eblame(ell))},m:s)
  $
]

== Shallow handlers: case analysis, continue

#let cb(e) = $⟦#e⟧$
#text(size: 0.55em)[
  $cb(e)$ means the no-handler compilation of $e$, ignoring context $Gamma$ and type $tau$.

  $p = lambda x : boolt. trueb$

  $q = lambda z : boolt. ife(mon(k,l,j,flat(p),trueb),mon(k,l,j,flat(p),trueb),falseb)$.

  $e_1' = lambda x. apply(cb(p),x)$, $e_2' = lambda z. apply(cb(q),z)$.

  $"Perform"(ell,e,v) = apply(perform(effcheck,tau:boolt),tuple(ell,tuple(e,v)))$

  $
    &apply(H_p,(lambda \_. "target")) \
    &quad = apply(H_p,(lambda \_. "Perform"(k,e_2',trueb))) \
    &quad estep1 ife(apply(H_p,(lambda \_. apply(e_2',trueb))),apply((lambda x. x),trueb),eblame(k)) \
    &quad estep1 ife(apply(H_p,(lambda \_. ife("Perform"(k,e_1',trueb),"Perform"(k,e_1',trueb),falseb))),apply((lambda x. x),trueb),eblame(k)) \

    &quad estep1 ife((ife(apply(H_p,(lambda \_. apply(e_1',trueb))),
    apply((lambda x. ife(x,"Perform"(k,e_1',trueb),falseb)),trueb),eblame(k))), \
    &quad quad quad quad apply((lambda x. x),trueb),eblame(k)) \

    &quad estep1 ife(apply((lambda x. ife(x,"Perform"(k,e_1',trueb),falseb)),trueb),apply((lambda x. x),trueb),eblame(k)) \
    &quad estep1 ife("Perform"(k,e_1',trueb),apply((lambda x. x),trueb),eblame(k))
  $
]

#pause

#note[Fix: *reinstall* handler over the whole if/else]

== #T3 · Whole-program shallow handling

#text(size: 0.9em)[
$
T3(e) &= apply(wraps[tau^*], (lambda \_ : unit. e')) quad "where" compile(type(dot,e,tau),e') \
wraps &= Lambda alpha. med lambda f: teff(unit,hc,alpha). apply(hcheck, f) \
hcheck &= mu h. handler({effcheck -> lambda tuple(l,tuple(e,v)). lambda k. apply(h,(lambda \_. ife(apply(e,v),apply(k,v),eblame(l))))}, m: s)
$
]

- Shallow: the handler is gone after one $effcheck$.
- The wrapper installs the first handler.
- Handler reinstall itself on invocation.

== Translation #T3: theorems

#thm[Theorem 3.9 (T3 Type Preservation)][
  If $type(dot,e,tau)$ and $T3(e) = e'$, then $type(dot,e',tau^*,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,hc,boolt),alpha)) -> alpha in Sigma(heffcheck)$
]

#thm[Theorem 3.10 (T3 Observable Semantics Equivalence)][
  If $T3(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
]

== Three translations side by side

#table(
  columns: (auto, 1fr, 1fr, 1fr),
  inset: 0.43em,
  stroke: 0.5pt + nu-purple-30,
  fill: (x, y) => if y == 0 { nu-purple-10 },
  [], [*#T1*], [*#T2*], [*#T3*],
  [Compiler], [in-place], [no-handler], [no-handler],
  [Handler mode], [deep], [deep], [shallow],
  [Handler placed], [at each check], [whole program], [whole program],
  [Reinstalled by], [—], [continuation + predicate wrapper], [handler clause],
  [Types], [unchanged], [$tau^*$], [$tau^*$],
  [Proven], [types + semantics], [types + semantics], [types + semantics],
  [*Redex* Model], [Yes], [Yes], [Yes],
)

// ---------------------------------------------------------------------------
= V. OCaml implementation and extensions <implementation>

== Contracts as OCaml attributes

OCaml 5 has *effect handlers*. A *rewriter* (ppx, a compile-time source transformation) reads contract *attributes* and generates checking code, following #T2 and #T3.

#table(
  columns: (auto, 1fr),
  inset: 0.55em,
  stroke: 0.5pt + nu-purple-30,
  fill: (x, y) => if y == 0 { nu-purple-10 },
  [*Attribute*], [*Meaning*],
  [`let[@contract c] x = e`], [Place contract `c` on value or function `x`],
  [`[%contract_main] e`], [Install the contract wrapper around `e`],
  [`let%contract_main f = e`], [Install the contract wrapper on `f`],
)

== OCaml contract syntax

#text(size: 0.76em)[#table(
  columns: (1.05fr, 1fr),
  inset: (x: 0.55em, y: 0.3em),
  stroke: 0.5pt + nu-purple-30,
  fill: (x, y) => if y == 0 { nu-purple-10 },
  [*Syntax*], [*Meaning*],
  [`c`: identifier or `(fun x -> ...)`], [Flat predicate. must return `bool`],
  [`c1 @-> c2`], [Function contracts],
  [`dep c1 (fun x -> c2)`], [Dependent contracts],
  [`dep_args [(x, c1); ...] (fun x ... -> c2)`], [Dependent contracts alternative syntax],
  [`(c1, c2)`], [Tuple contracts],
  [`box c`], [Box contracts],
  [`vector c`], [Vector contracts],
  [`[@effect_contract Op (c1 |> c2)]`], [Effect contracts],
)]

== OCaml example: flat contracts

#text(size: 0.85em)[#code[#raw("(* flat.ml *)\n" + read("ocaml-examples/flat.ml"), lang: "ocaml", block: true)]]

== OCaml example: function contracts

#text(size: 0.85em)[#code[#raw("(* function_contract.ml *)\n" + read("ocaml-examples/function_contract.ml"), lang: "ocaml", block: true)]]

#small[The callback must return a three-character string. The bad callback returns `"wrong7"`.]

== OCaml example: dependent contracts

#text(size: 0.85em)[#code[#raw("(* dependent.ml *)\n" + read("ocaml-examples/dependent.ml"), lang: "ocaml", block: true)]]

#small[The callback must return `"ID"` followed by its input; `"[7]"` fails despite having length three.]

== OCaml: dependent contracts · `dep_args`

#text(size: 0.85em)[#code[#raw("(* dependent_args.ml *)\n" + read("ocaml-examples/dependent_args.ml"), lang: "ocaml", block: true)]]

#small[`y` must exceed `x`, and the callback result must include both inputs in order.]

== Beyond the model: tuple contracts

#text(size: 0.9em)[#code[#raw("(* tuple.ml *)\n" + read("ocaml-examples/tuple.ml"), lang: "ocaml", block: true)]]

#small[The first component must return a negative value; it returns `1` instead.]

== Beyond the model: box contracts

#text(size: 0.9em)[#code[#raw("(* box_contract.ml *)\n" + read("ocaml-examples/box_contract.ml"), lang: "ocaml", block: true)]]

#small[The client is blamed for writing a nonpositive value to the protected box.]

== Beyond the model: vector contracts

#text(size: 0.9em)[#code[#raw("(* vector_contract.ml *)\n" + read("ocaml-examples/vector_contract.ml"), lang: "ocaml", block: true)]]

#small[The client is blamed for writing a nonpositive value to the protected vector.]

== Beyond the model: contracts with state

#text(size: 0.68em)[#code[#raw("(* state.ml *)\n" + read("ocaml-examples/state.ml"), lang: "ocaml", block: true)]]

- Inspired by Trace Contracts @cameron2023trace.

== Effect contracts: request and response

#let identity-lines = read("ocaml-examples/identity_effect.ml").split("\n")
#text(size: 0.68em)[#code[#raw(
  "(* identity_effect.ml *)\n" + identity-lines.slice(0, 9).join("\n")
  + "\n(* handle_identity: effect handler omitted *)\n\n"
  + identity-lines.slice(18).join("\n"), lang: "ocaml", block: true,
)]]

== Effect contracts: higher-order effects

#let exchange-lines = read("ocaml-examples/effect_higher_order.ml").split("\n")
#text(size: 0.67em)[#code[#raw(
  "(* effect_higher_order.ml *)\n" + exchange-lines.slice(0, 11).join("\n")
  + "\n\n(* Handler: Exchange (func, input) -> func input; return (fun x -> 3) *)\n\n"
  + exchange-lines.at(12) + "  (* bad callback result: blame main *)\n"
  + exchange-lines.at(13) + "  (* bad returned result: blame run2 *)\n"
  + exchange-lines.at(14) + "  (* bad callback input: blame run3 *)\n"
  + exchange-lines.at(15) + "  (* bad returned input: blame main *)",
  lang: "ocaml", block: true,
)]]

#small[Each run is independent.]

== Effectful contract capabilities

With state and effect contracts, the implementation covers the capabilities listed by #cite(<cameron2024effectful>, form: "prose"):

#text(size: 0.85em)[#grid(
  columns: (1fr, 1fr),
  gutter: 0.5em,
  [
    - #rn("ALLOW CALL"): state marks allowed calls
    - #rn("EXCEPTIONS"): effects constrained by contracts
    - #rn("FRAMING"): only some boxes may change
    - #rn("GHOST STATE"): state only contracts see
    - #rn("MUST CALL"): state bit set on call
  ],
  [
    - #rn("NON-REENTRANCE"): set on entry, cleared on exit
    - #rn("PURE"): reject every effect
    - #rn("RESTRICTED EFFECTS"): reject some effects
    - #rn("TERMINATION"): track input size
    - #rn("UNION CONTRACTS"): track checking tree#footnote("Requires implementing a customized contract system, adapted but can be wrong")
  ],
)]

- The prototype supports Main-Effect Contracts and uses global state.
- Scoped Contract-Handler Contracts is unsupported#footnote([Manually place `%contract_main_states` has similar behavior.]).

// ---------------------------------------------------------------------------
= VI. Conclusion <conclusion>

== Contract checking as effects

- #T1 puts a handler at each flat check: closest to the source monitor.
- #T2 and #T3 put a handler around the program, deep and shallow.
- All three relate source and target under the observable results we defined.
- In-place *shallow* handler does not type check under our type system.

#note[
  Formal expressiveness #cite(<felleisen1991expressive>) is not achieved.

  But #T1 is a "local homomorphic compiler".

  Conjecture: Contracts do not add extra expressiveness to Effect handlers.
]

== Toward a centralized handler

- #T2: Two (2) handlers in continuation and predicate.
- #T3: One (1) handler reinstall itself on the top of program.
- An enclosing state handler could coordinate checks across all three designs. Its scope and interaction with checking remain open.

#note[
  Centralized handler is _fuzzy_.

  - #T3 case is a centralized handler?
  - State handlers make all contracts execute under a single context, centralized?
]

== Performance concerns

- Formal step count is different from real world implementation.
- Handler placement and handler semantics affect performance.
- In OCaml: *deep* handler is faster than *shallow* handler.
- Comparing #T2 and #T3 performance#footnote("Preliminary results on small programs"), #T2 (deep) is faster than #T3 (shallow).

== Future directions

- Expressiveness proof, #T1 in-place handler is a promising candidate.
  - #lange+monitors compiles to #lange with in-place compiler
- Contract-Handler Contracts OCaml implementation.
- Translation from $mono("EFFECTS")$ by @cameron2024effectful to #lange.
// - Blame Correctness and Monitor Completeness

= References

==

#text(size: 0.72em)[
  #bibliography("/refs.bib", style: "chicago-author-date", title: none)
]

#nu-focus[
  Thank you
  #v(0.5em)
  #text(size: 0.6em, weight: "regular")[
    Questions are welcomed.

    Slides: https://nganhkhoa.github.io/master-thesis/slides.pdf
    Dissertation: https://nganhkhoa.github.io/master-thesis/default.pdf
  ]
]
