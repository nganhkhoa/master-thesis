#import "@preview/great-theorems:0.1.2": great-theorems-init
#import "/proofs/setup.typ": appendix-theorem, appendix-definition
#import "/models/language.typ": *
#import "/utils.typ": load-bib, no-ref

#show: no-ref
#show: great-theorems-init

// Use the shared theorem counter with numeric chapter numbers in the body.
#let theorem = appendix-theorem.with(numbering: "1.1")
#let definition = appendix-definition.with(numbering: "1.1")

== #langb Language <chapter-base>

The purpose of this section is to introduce the typed call-by-value #langb language, extended from PCF @gordon1977lcf. This language contains the common values, expressions, types, type rules and semantics that are shared between #langc and #lange.

The language supports the basic types $tau$ of unit $unit$, numbers $numt$, booleans $boolt$, tuples $tuple(tau,tau)$, and lambdas (or functions) $tau -> tau$. Values $v$ are variables $x$, unit $unit$, numbers $n$, booleans $trueb,falseb$, tuples $tuple(v_1,v_2)$, and lambdas $lambda x : tau. e$. It also supports expressions $e$ that are applications $apply(e_1,e_2)$, and operations under numbers, booleans, and tuples. It also supports an if/else expression $ife(e_1,e_2,e_3)$. The $unit$ type and value are used to build delayed evaluation, $lambda x : unit . e$. Because the variable in a delayed function is not used, we often write $lambda \_. e$ (with or without type). They are intended to be used in #lange, while they appear extra in #langc. The full syntax for #langb is provided in @base-syntax.

#definition(title: [#langb Free Variables])[
Let $"fv"(e)$ denote the set of free term variables in $e$. It is defined recursively by:

$
"fv"(x) &= {x} \
"fv"(lambda x : tau. e) &= "fv"(e) \\ {x} \
"fv"(apply(e_1,e_2)) &= "fv"(e_1) union "fv"(e_2).
... &= ...
$

Constants have no free variables. For each remaining expression form, the free variables are the union of the free variables of its subexpressions. The definition extends to #langc and #lange in the same way, accounting for their binding forms.
]

The typing judgement $type(Gamma,e,tau)$ is read as "under context $Gamma$, expression $e$ has type $tau$". The context is an _unordered list_ of bindings from a variable to its type, $x : tau$. The typing judgement is defined with weakening: if $type(Gamma,e,tau)$ then $type(Gamma\,x:tau',e,tau)$ for $x in.not "fv"(e)$. The rules are standard type derivations and are defined in @base-type-rules. We define the notion of well-typed, closed, and program as below.

#definition(title: [#langb Well-Typed Expression])[
An expression $e$ is _well-typed_ if $type(Gamma,e,tau)$ for some context $Gamma$ and type $tau$.
]

#definition(title: [#langb Closed Expression])[
An expression $e$ is _closed_ if $type(dot,e,tau)$ for some type $tau$.
]

#definition(title: [#langb Program])[
A closed expression is a _program_.
]

The semantics of #langb follow call-by-value with an evaluation context $E$ defined as left-to-right evaluation. An expression can be uniquely decomposed into $E[e]$, where $e$ is a redex. We denote redex reduction by $e_1 stepx e_2$, and the whole expression steps by #rn("Step"). We define $e_1 step1 e_2$ as the _reflexive transitive closure_ of $e_1 step e_2$.

Rule #rn("S-App") replaces _free_ occurrences of $x$ in body $e$ with value $v$. Rules #rn("S-If-True") and #rn("S-If-False") advance the if expression to its truthful branch or falsy branch. Tuple projections #rn("S-Inj-Left") and #rn("S-Inj-Right") take the left or right value from the tuple respectively. For operations on numbers and booleans, we define a $delta$ function that takes in the arguments and operator, then outputs the correct result. Rules #rn("S-Zero-0") and #rn("S-Zero-n") check if the number provided is a zero value or not.

By @langb-Type-Safety, a program in #langb does not get stuck, as proven by progress and preservation.

#theorem(title: [#langb Type Safety])[

  1. If $type(dot, e, tau)$ and $e step e'$ then $type(dot,e',tau)$
  2. If $type(dot, e, tau)$ then $e$ is a value or $e step e'$ for some $e'$.
] <langb-Type-Safety>

#include "/models/base.typ"
#include "/models/base-type-rules.typ"
#include "/models/base-reduction-rules.typ"
