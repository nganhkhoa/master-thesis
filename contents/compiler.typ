#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/simplebnf:0.1.2": *
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "@preview/great-theorems:0.1.2": great-theorems-init, mathblock

#import "/models/language.typ": *
#import "/proofs/setup.typ": appendix-theorem, appendix-lemma, appendix-definition, appendix-number, proof, rn, mathcounter

#import "/utils.typ": load-bib, no-ref

#show: no-ref

#show: great-theorems-init

#let theorem = appendix-theorem
#let lemma = appendix-lemma
#let definition = appendix-definition.with(numbering: "1.1")
#let corollary = mathblock(blocktitle: "Corollary", counter: mathcounter, numbering: "1.1")

= Translating #langc to #lange <chapter-compiler>

This chapter presents three translations from #langc to #lange and their correctness theorems. Each translation turns flat contract checks into effect invocations, while decomposing function and dependent contracts into monitors on arguments and results. Representing checks as effects separates the point where a check is requested from the handler that carries it out. This separation is motivated in part by runtime verification, where a monitor can intercept events from a running program and enforce a checking policy; similarly, a centralized effect handler can intercept contract-checking requests from multiple program locations. The translations differ in where they place these handlers.

Following the semantics of contracts by @robert2002contracts, function contracts and dependent contracts can be decomposed as follows:

$
mon(k,l,j,kappa_1 -> kappa_2,e) &eq.delta apply((lambda f. lambda x. mon(k,l,j,kappa_2, apply(f, mon(l,k,j,kappa_1,x)))), e) \
mon(k,l,j,dep(kappa_1, lambda y. kappa_2),e) &eq.delta apply((lambda f. lambda x. mon(k,l,j,kappa_2[y:=mon(l,j,j,kappa_1,x)], apply(f, mon(l,k,j,kappa_1,x)))), e) \
$

Function contracts wrap monitors around their arguments and a monitor around the result of the function. Similarly, dependent contracts do so, except the range contract is updated to use a monitored version of their argument. The process is recursive until contracts are flat contracts. Monitors of flat contracts then become effect invocations.

Let's define the contract checking effect $heffcheck$ with a single operation $effcheck$. The program after contract decomposition consists of only flat contracts. And because flat contracts become effect invocations, we need to answer these questions: what are the effect inputs, what do handlers do, and where should handlers be placed? These are discussed when we analyze the translations, starting with handler placement.

The first translation #T1 places handlers where the effect is invoked, and they can be either shallow or deep. For #T1, we discuss both handler modes and define the in-place compiler using a deep handler. The other two translations try to "pull" handlers away from effect invocation: #T2 uses a deep handler, and #T3 uses a shallow handler.

We distinguish a compiler, which operates on a typed expression that may be open, from a translation, which operates on a whole program.

#definition(title: [Compiler])[

A _compiler_ is a type-directed relation between a #langc typing judgment $type(Gamma,e,tau)$ and a #lange expression $e'$. Therefore, a compiler is a local program modification.
]

#definition(title: [Translation])[

A _translation_ takes a #langc *program* and yields an #lange *program*. Therefore, a translation is a whole program modification. By program-to-program translation, all contract checking effects (if they exist) are handled, as per #lange type safety.
]

== Translation #T1 - In-Place Handlers

This section describes the first translation, #T1. The translation first decomposes monitors of function and dependent contracts into monitors of flat contracts. Then monitors of flat contracts are converted into a handler over a contract checking effect invocation. This section starts out discussing the effect signature and the handler design. Then the definition of an in-place compiler is given, alongside its theorem. Finally, the translation rule and its theorem are given.

A flat monitor is converted into a direct handler around an effect invocation. Below is the idea, with the handler mode $m$, handler function $f$, and effect input(s) $e_3$ undefined.

$
mon(k,l,j,flat(e_1),e_2) "becomes" handle({ effcheck -> f }, apply(perform(effcheck), e_3), m:m)
$

To decide what handler function and effect input(s) should be, take a look at contract semantics for monitors of flat contracts by @robert2002contracts:

$
mon(k,l,j,flat(e),v) eq.delta ife(apply(e,v),v,blame(k,j))
$

The handler function $f$ should have some form closer to the if else expression that eventually blames the party. The handler only has access to what it is given as input $e_3$, and from the semantics, it needs three items: the predicate, the protected value, and the blaming party labels. To pack these three values, tuples can be used. Let the handler be #h1; the conversion looks like the following:

$
mon(k,l,j,flat(e_1),e_2) "becomes" handle(h1, apply(perform(effcheck), tuple(k,tuple(lambda x. apply(e_1,x),e_2))), m:m) \
$

The lambda delays evaluation of the predicate expression $e_1$ to mirror the source semantics. A monitor of a flat contract first evaluates the protected expression $e_2$ to a value, and only then evaluates and applies the predicate. In the call-by-value #lange language, placing $e_1$ directly in the operation argument would instead evaluate it before $e_2$, potentially changing blame if it blames on its way during computation of the predicate function.

Following this setup, we first consider the signature for $effcheck$ in $Sigma$:

$
effcheck : forall alpha. tuple(blab, tuple(teff(alpha,eff,boolt),alpha)) -> alpha in Sigma(heffcheck)
$

The operation $effcheck$ takes a tuple of 3 items: the party label, the predicate, and the contract checking value. The effect for the predicate $eff$ is unknown at this time, and will be clarified when the rules are discussed. The handler for the effect is:

$
h1 &= {effcheck -> lambda tuple(l,tuple(e,v)). lambda k. ife(apply(e,v),apply(k,v),eblame(l))} \
&#text([where $lambda tuple(l,tuple(e,v))$ deconstructs the value into a tuple pattern])
$

This handler has only the operation $effcheck$, where it takes in a tuple $tuple(l,tuple(e,v))$ for $l$ the blame label, $e$ the predicate, and $v$ the protected value. Then it runs the if else expression similarly to how a monitor for flat contracts is run. The true branch, however, invokes the continuation $k$ to exit the handler and resume execution.

The only piece left is handler semantics. Either a shallow handler or a deep handler can be used, and choosing either of them should preserve semantics.

- Using a deep handler. Typing rule #rn("T-E-Handle") requires the handler clauses to satisfy #rn("T-E-Ops-Deep"). The typing of the continuation has the "left over" effect not resolved by the handler. Leftover effects are empty $mteff$. Then the signature for the contract checking effect is $ effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$. At runtime, the captured continuation is $k = lambda x. handle({...},x,m:d)$ because the captured continuation is a hole $square.stroked$. Because the continuation is invoked with a value (call-by-value), $apply(k,v) estepx handle({...},v,m:d) estepx v$.

- Using a shallow handler. Typing rule #rn("T-E-Handle") requires the handler clauses to satisfy #rn("T-E-Ops-Shallow"). The typing of the continuation has the effect resolved by the handler and "left over" effects. Leftover effects are empty. Then the signature for the contract checking effect is $ effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$. At runtime, the captured continuation is $k = lambda x. x$ because the captured continuation is a hole $square.stroked$. The continuation application reduces $apply(k,v) estepx v$.

// A deep handler has an advantage for typing in this construction, since it does not require this extra effect in the surrounding context. A shallow handler takes fewer reduction steps in the formal semantics#footnote("In real world implementations, deep handlers are faster than shallow handlers.").

Consider using a deep handler; it benefits the compiler because typing is straightforward. Every effect invocation is handled immediately; subsequent computation(s) are effect-free.

From the above analysis, we apply recursion to ensure the whole expression is compiled. The compilation is type-directed because we compile from one typed language to another typed language. @definition-in-place-compiler defines the "in-place compiler" where flat contract conversion uses a deep handler wrapped around a checking effect $heffcheck$ invocation.

#definition(title: [In-place compiler])[

  The in-place compiler is defined by judgement $compile(type(Gamma,e,tau),e',m:l)$. The compiler takes an #langc expression $e$ of type $tau$ under context $Gamma$ and outputs an #lange expression $e'$. Rules under this compiler are prefixed with #rn("Compile-InPlace").
] <definition-in-place-compiler>

We continue to discuss the in-place compiler _using a deep handler_ for flat contract translation. The compiler compiles flat contracts into an effect invocation wrapped with the handler #h1 as in #rn("Compile-InPlace-Flat"). The rules for function contracts #rn("Compile-InPlace-Func") and dependent contracts #rn("Compile-InPlace-Dep") decompose the domain and range contracts and apply them again using a lambda, as described previously. The new lambdas are created using new variables. Newly introduced monitors during decomposition follow the indy semantics of @christos2011correct, and swap their labels.

#figure(caption: [Selective In-Place Compiler Rules])[
#rule-set(
  prooftree(rule(
    name: [Compile-InPlace-Flat],
    $compile(type(Gamma,e_1,tau -> boolt), e_3,m:l)$,
    $compile(type(Gamma,e_2,tau), e_4,m:l)$,
    $x in.not "dom"(Gamma) union "fv"(e_3)$,
    $tau_k = teff(alpha,mteff,tau)$,
    $h1 = {effcheck -> Lambda alpha. lambda tuple(l,tuple(e,v)): tuple(blab,tuple(alpha->boolt,alpha)). lambda k: tau_k. ife(apply(e,v),apply(k,v),eblame(l))}$,
    $e_5 = handle(h1, apply(perform(effcheck, tau: tau), tuple(k, tuple(lambda x : tau. apply(e_3,x), e_4))), m:d)$,
    $compile(type(Gamma,mon(k,l,j,flat(e_1),e_2),tau), e_5, m:l)$,
  )),

  prooftree(rule(
    name: [Compile-InPlace-Func],
    $f,x in.not "dom"(Gamma)$,
    $compile(type(Gamma,e_1,tau_1 -> tau_2), e_2,m:l)$,
    $e_w = lambda f : tau_1 -> tau_2. lambda x : tau_1. mon(k,l,j,kappa_2,apply(f, mon(l,k,j,kappa_1,x)))$,
    $compile(type(Gamma, e_w, (tau_1 -> tau_2) -> (tau_1 -> tau_2)), e_3, m:l)$,
    $compile(type(Gamma,mon(k,l,j,kappa_1->kappa_2,e_1),tau_1 -> tau_2),apply(e_3, e_2), m:l)$,
  )),

  prooftree(rule(
    name: [Compile-InPlace-Dep],
    $f,x in.not "dom"(Gamma) union {y} union "fv"(kappa_1,kappa_2)$,
    $compile(type(Gamma,e_1,tau_1 -> tau_2), e_2, m:l)$,
    $e_w = lambda f : tau_1 -> tau_2. lambda x : tau_1. mon(k,l,j,kappa_2[y:=mon(l,j,j,kappa_1,x)],apply(f, mon(l,k,j,kappa_1,x)))$,
    $compile(type(Gamma,e_w,(tau_1 -> tau_2) -> (tau_1 -> tau_2)), e_3, m:l)$,
    $compile(type(Gamma,mon(k,l,j,dep(kappa_1, lambda y. kappa_2),e_1),tau_1 -> tau_2),apply(e_3, e_2), m:l)$,
  )),
)
#v(1em)
] <compiler-in-place-rules>

Other compilation rules are homomorphic over $e in langc$. Observe closely, this in-place compiler produces no term with effects. The only place where an effect occurs is in the result of flat contract compilation, but it is wrapped under a handler in-place, resolving the effect.

@compiler-type-ts-in-place states that types are preserved after in-place compilation, given function type equality $tau_1 -> tau_2 eq.delta teff(tau_1,mteff,tau_2)$. @compiler-type-ts-in-place-closed extends the theorem for closed programs.

#theorem(numbering: "1.1", title: "In-Place Compiler Type Preservation")[

  If $compile(type(Gamma,e,tau),e',m:l)$, then $type(Gamma,e',tau,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts-in-place>

#corollary(title: "Closed-Program In-Place Compiler Type Preservation")[

  If $compile(type(dot,e,tau),e',m:l)$, then $type(dot,e',tau,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts-in-place-closed>


Our first translation $T1 in langc e times lange e$ follows immediately from the in-place compiler for any well-typed source program.

#definition(title: [Translation #T1])[
$
T1(e) = e' "where" compile(type(dot,e,tau),e',m:l)
$
] <translation-t1>

Because the in-place compiler preserves type, the translation #T1 preserves type as well. Translation #T1 also preserves semantics based on observable semantics. If the source program evaluates to a boolean, the translated program(s) also evaluate to the same boolean. If the source program evaluates to a blame at party $k$, the translated program(s) evaluate to an error with the same label $k$. For this observable semantics, we define result $r in langc$ and its equivalent result in $rel(r) in lange$ in @observable-semantics.

#figure(caption: [Observable result])[
Let $r = b | blame(k,j)$, and let $rel(r)$ be defined as:

$
rel(r) = cases(
  b "if" r = b,
  eblame(k) "if" r = blame(k,j),
)
$
] <observable-semantics>

#theorem(numbering: "1.1", title: "T1 Type Preservation")[

  If $type(dot,e,tau)$ and $rn("T1")(e) = e'$, then $type(dot,e',tau,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <t1-type-preservation>

#theorem(numbering: "1.1", title: "T1 Observable Semantics Equivalence")[

  If $rn("T1")(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
] <t1-observable-semantics-equivalence>

=== Translation #T1s - with shallow handlers

Replacing deep handlers with shallow handlers on the in-place compiler disrupts type preservation. Consider the in-place expression $handle(h1,apply(perform(effcheck,tau:tau),v),m:s)$, where $h1$ is the checking handler above and $v$ contains the label, predicate, and protected value. To give the whole expression the empty effect $mteff$, rule #rn("T-E-Handle") requires the operation clause of $h1$ to type check under $mteff$. By #rn("T-E-Ops-Shallow"), however, its continuation $k$ has type $teff(tau,effs(heffcheck),tau)$: applying $k$ may invoke $heffcheck$ because the shallow handler is no longer installed. Rule #rn("T-E-App") therefore cannot type $apply(k,v)$ under $mteff$. Moreover, with the shallow signature above, applying the predicate also requires $effs(heffcheck)$. Thus the application of $perform(effcheck,tau:tau)$ can be typed inside the handle, but the checking clause fails the handler-typing premise unless another handler resolves these effects. This is a limitation of the in-place shallow construction under our type system, not a claim that every shallow handler fails to type check.

Alternatively, the in-place expression can be typed with the surrounding effect $effs(heffcheck)$, allowing the checking clause to apply both the predicate and the shallow continuation. The resulting expression, however, is not yet a complete #lange program, which must be typed under $mteff$. A whole-program deep handler can discharge the remaining effect, but its use defeats the purpose of choosing shallow handlers for the in-place checks. Operationally, each check already has its own shallow handler, so we expect it to be sufficient for this construction; the remaining effect reflects the limitations of the type system rather than a demonstrated need for an additional runtime handler.

Regardless, in the untyped world, such a compiler can be a translation and satisfies observable semantics equivalence.

#definition(title: [In-place compiler (shallow)])[

  The in-place compiler (shallow) is defined by judgement $compile(type(Gamma,e,tau),e',m:s)$. The compiler takes an #langc expression $e$ of type $tau$ under context $Gamma$ and outputs an untyped #lange expression $e'$.
] <definition-in-place-compiler-shallow>

#definition(title: [Translation #T1s])[
$
T1s(e) = e' "where" compile(type(Gamma,e,tau),e',m:s)
$
] <translation-t1s>


#theorem(numbering: "1.1", title: "T1s Observable Semantics Equivalence")[

  If $T1s(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.

  Where $e'$ reduces under the untyped semantics of #lange. Assuming that effect look up is strictly upwards for a matching operation in closest handler.
] <t1s-observable-semantics-equivalence>



// As previously mentioned, using deep handlers add a few more step for each contract checking effect. However, because the type system is too strict on effect typing, the in-place compiler using shallow handlers adds effect without an easy way of removing them. Therefore, we provide a semantic equivalence proof for this translation and assume the translation is untyped.

=== No-Handler Compiler

Translation #T1 establishes a direct correspondence between contract monitors and in-place handlers, but each flat check installs its own handler. Since these handlers have the same structure, we can ask whether contract checks can instead be intercepted by a single, centralized handler. This question is loosely motivated by runtime verification, where a monitoring component observes events from a running program and applies a checking policy. Handler placement may also affect performance, for example by changing how often handlers are installed or reinstated, so exploring alternative designs is worthwhile. Moving the handler away from each check, however, weakens the direct structural correspondence between a source monitor and its translation and requires care to preserve the behavior of checks. As a step toward studying centralized handling, we first define a compiler that emits contract-checking effects without installing handlers.


#definition(title: [No-Handler compiler])[

  The No-Handler compiler is defined by judgement $compile(type(Gamma,e,tau),e')$. The compiler takes an #langc expression $e$ of type $tau$ under context $Gamma$ and outputs an #lange expression $e'$. Rules under this compiler are prefixed with #rn("Compile-NoH").
] <definition-no-handler-compiler>

Under the No-handler compiler, the flat contract compilation rule is adjusted from the in-place compiler to remove the handler installation as in #rn("Compile-NoH-Flat"). Rules #rn("Compile-NoH-Func") and #rn("Compile-NoH-Dep") both mirror the in-place compiler. Because this compiler produces an extra effect, the compiled output can only be typable if it declares effects $effs(heffcheck)$ into lambdas as in #rn("Compile-NoH-Lambda"). This should allow the type system of #lange to type check any output expression under effect $effs(heffcheck)$.

Lambdas are added with effects, $effs(heffcheck)$, so it is required that some function types are also given the effects. Types from #langc moving into #lange must be modified. Finding the correct function that requires changing during compilation is hard; therefore, the compiler performs type conversion for every type migration. The type conversion is defined using operator $dot^*$ over types $tau in langc$ that converts into $tau in lange$. The operator is also used for context $Gamma$, where every binding's type is converted. In short, this is a recursive function over types, where $(tau_1 -> tau_2)^* eq.delta teff(tau_1^*,effs(heffcheck),tau_2^*)$ is the only important rule adding functions with effects $effs(heffcheck)$. The full type conversion rules are defined in @type-conversion.

#figure(caption: [Selective No-Handler Compiler Rule])[
#rule-set(
  prooftree(rule(
    name: [Compile-NoH-Flat],
    $compile(type(Gamma,e_1,tau -> boolt), e_3)$,
    $compile(type(Gamma,e_2,tau), e_4)$,
    $x in.not "dom"(Gamma) union "fv"(e_3)$,
    $e_5 = apply(perform(effcheck, tau: tau^*), tuple(k, tuple(lambda^effs(heffcheck) x : tau^*. apply(e_3,x), e_4)))$,
    $compile(type(Gamma,mon(k,l,j,flat(e_1),e_2),tau), e_5)$,
  )),

  prooftree(rule(
    name: [Compile-NoH-Lambda],
    $compile(type(Gamma\,x:tau_1,e,tau_2),e')$,
    $compile(type(Gamma,lambda x : tau_1 . e, tau_1 -> tau_2), lambda^effs(heffcheck) x: tau_1^*. e')$,
  )),
)
#v(1em)
] <compiler-no-handler-rules>

@compiler-type-ts states that the no-handler compiler preserves type up to type conversion, and type checks over the effect $effs(heffcheck)$. A compiled program [from the no-handler compiler] should be typed under the new effect signature.

$
effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)
$

This updated signature says that the predicate can invoke the contract checking effect. As in the in-place compiler, the fresh lambda delays evaluation of the predicate expression until after the protected expression has evaluated; its latent effect accounts for checks performed while evaluating or applying that predicate.

#theorem(numbering: "1.1", title: "No-Handler Compiler Type Preservation")[

  If $compile(type(Gamma,e,tau),e')$, then $type(Gamma,e',tau^*,eff:effs(heffcheck))$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts>

#corollary(title: "Closed-Program No-Handler Compiler Type Preservation")[

  If $compile(type(dot,e,tau),e')$, then $type(dot,e',tau,eff:effs(heffcheck))$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts-closed>

The next section is an analysis of why placing a handler over the whole program is not straightforward. Then subsequent sections introduce translations #T2 and #T3.

== Case Analysis - Moving Handler out

Using the handler in #T1 and placing it over the whole program cannot work with dependent contracts. @naive-handler-stuck illustrates an example where a source program using a dependent contract is compiled using the no-handler compiler and the whole program is wrapped under the #h1 handler of #T1. The handler semantics is chosen as deep to re-install the handler after every check.

The displayed reductions retain the compiler’s fresh lambdas around predicates. In particular, the range predicate delays the dependent check until the handler applies it.

The execution gets stuck because a dependent contract invokes a contract checking effect without a handler. During dependent contract range contract checking, it is under a handler context. The handler is now pushed into the continuation. Therefore, a contract check under a handler context has no handler.

To solve this problem, we must re-install the handler manually. This is the key idea for translations #T2 and #T3.

#figure(caption: "Naive handler stuck")[
#align(left, stack(
  grid(
    columns: (auto, auto),
    align: (left, left),
    gutter: 1em,

    [], [$apply(mon(k,l,j,dep(flat(e_1), lambda y. flat(e_2)), f), 42)$],
    [], grid.cell(align: right, [where $e_1 = lambda x. trueb$, $e_2 = lambda x. x > y$, $f = lambda x. x + x$, and $e_4 = lambda z. apply(e_1,z)$]),
    [$arrow.r.twohead.bar$], [$apply((lambda x_1. apply(perform(effcheck, tau: numt), tuple(k, tuple(e_3, apply(f, (apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, x_1))))))))), 42)$],
    [], grid.cell(align: right, [where $e_3 = lambda z. apply(e_2[y:=apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, x_1)))],z)$]),
  ),
  v(1em),
  line(length: 100%),
  v(1em),

  grid(
    columns: (auto, auto),
    align: (left, left),
    gutter: 1em,

    [], [$apply(handler(h1, m: d), lambda \_. (apply(lambda x_1. apply(perform(effcheck, tau: numt), tuple(k, tuple(e_3, apply(f, (apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, x_1)))))))), 42)))$],

    [$estep$], [$handle(h1, (apply(lambda x_1. apply(perform(effcheck, tau: numt), tuple(k, tuple(e_3, apply(f, (apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, x_1)))))))), 42)), m: d)$],
    [$estep$], [$handle(h1, apply(perform(effcheck, tau: numt), tuple(k, tuple(e'_3, apply(f, (apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, 42)))))))), m: d)$],
    [], grid.cell(align: right, [where $e'_3 = lambda z. apply(e_2[y:=apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, 42)))],z)$]),
    [$estep1$], [$handle(h1, apply(perform(effcheck, tau: numt), tuple(k, tuple(e'_3, apply(f, 42)))), m: d)$],
    [$estep1$], [$handle(h1, apply(perform(effcheck, tau: numt), tuple(k, tuple(e'_3, 84))), m: d)$],
    [$estep1$], [$ife(apply(e'_3,84),apply((lambda x. handle(h1, x, m: d)),84),eblame(k))$],
    [$estep1$], [$ife(84 > (apply(perform(effcheck, tau: numt), tuple(l, tuple(e_4, 42)))), apply((lambda x. handle(h1, x, m: d)),84),eblame(k))$],
    [], [_stuck_]
  ),
))

] <naive-handler-stuck>


#let wrapd = $kw("wrap")_d$
#let wraps = $kw("wrap")_s$


== Translation #T2 - Whole-Program Deep Handler

This section describes the translation #T2 using a wrapper to install a special handler that lives outside. It uses the no-handler compiler $compile(type(Gamma,e,tau),e')$.

After obtaining the compiled expression from the no-handler compiler, it needs to add a handler. Previously, the problem was that the predicate invokes the effect again without a handler because the original handler was moved into the continuation. This motivates building a handler that installs a handler at the predicate again.

$
{ effcheck -> lambda alpha. lambda tuple(l,tuple(e,v)). lambda k. ife(apply(handler(?), lambda \_. apply(e,v)), apply(k,v), eblame(l))}
$

The handler at the predicate should be itself again. Fortunately, #lange has recursive functions, which we can use to build recursive handlers. In @translation-t2, the translation #T2 wraps the no-handler compiled program under a recursive wrapper $wrapd$ that installs a handler $h_w$. Handler $h_w$ uses the wrapper on the predicate to install the handler again. The wrapper takes in a delayed function, so that it can install the handler, and that applies to the predicate application as well. It is polymorphic, because the wrapper at the predicate returns a boolean, while the wrapper at the no-handler compiled program returns whatever type the source program is, with type conversion.

#definition(title: [Translation #T2])[
#let hc = $effs(heffcheck)$
$
T2(e) &= apply(wrapd[tau^*], (lambda \_ : unit. e')) "where" compile(type(dot,e,tau),e') \
wrapd &= mu w : forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha). Lambda alpha. lambda f : teff(unit,hc,alpha). apply(handler(h_w, m: d), f) \
h_w &= {effcheck -> Lambda beta. lambda tuple(l,tuple(e,v)). lambda k : teff(beta,mteff,alpha). ife(apply(w[boolt], (lambda \_ : unit. apply(e,v))),apply(k,v),eblame(l))} \
$
#v(1em)
] <translation-t2>

@t2-type-preservation states that translation #T2 preserves the type up to type conversion. It also ensures that the translation produces a well-typed program in #lange. Type checking over the translated program is under the adjusted effect $effcheck$ signature where the predicate type has effects $effs(heffcheck)$.

#theorem(numbering: "1.1", title: "T2 Type Preservation")[

  If $type(dot,e,tau)$ and $T2(e) = e'$, then $type(dot,e',tau^*,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <t2-type-preservation>

@t2-observable-semantics-equivalence states that the semantics of the source program and translated program are equivalent up to observable semantics, previously defined in @observable-semantics.

#theorem(numbering: "1.1", title: "T2 Observable Semantics Equivalence")[

  If $T2(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
] <t2-observable-semantics-equivalence>


== Translation #T3 - Whole-Program Shallow Handler

The previous section uses a deep handler. This section applies the same idea, but uses a shallow handler.

The first thing to do is to adapt the translation #T2 wrapper to use a shallow handler. Unfortunately, this does not work as shown in the example on @t3-predicate-only-stuck. The source program is a monitor of a flat contract with a predicate performing two flat contract checks. The figure retains the fresh predicate lambdas introduced by the compiler. When the handler is placed at the predicate, it goes through the first check without a problem, and removes itself. Then the second check has no handler, and the program gets stuck.

#figure(caption: [Shallow handler on predicate])[
#let H = $kw("H")_p$
#let req = $kw("req")$
$
p &= lambda x : boolt. trueb \
e &= mon(k,l,j,flat(lambda z : boolt. ife(mon(k,l,j,flat(p),trueb), mon(k,l,j,flat(p),trueb), falseb)),trueb) \
req(k,p,v) &= apply(perform(effcheck, tau: boolt), tuple(k,tuple(p,v))) \
p' &= lambda^effs(heffcheck) x : boolt. trueb \
e_1 &= lambda^effs(heffcheck) x : boolt. apply(p',x) \
P &= lambda^effs(heffcheck) z : boolt. ife(req(k,e_1,trueb),req(k,e_1,trueb),falseb) \
e_2 &= lambda^effs(heffcheck) z : boolt. apply(P,z) \
e' &= req(k,e_2,trueb) "where" compile(type(dot,e,boolt),e')\
H &= mu h. handler({effcheck -> lambda tuple(l,tuple(e,v)). lambda k. ife(apply(h,lambda \_ : unit. apply(e,v)),apply(k,v),eblame(l))}, m: s) \
I &= lambda x : boolt. x \
C &= lambda x : boolt. ife(x,req(k,e_1,trueb),falseb)
$
#line(length: 100%)
$
&apply(H,lambda \_ : unit. e') \
&estep1 ife(apply(H,lambda \_ : unit. apply(e_2,trueb)),apply(I,trueb),eblame(k)) \
&estep1 ife(ife(apply(H,lambda \_ : unit. apply(e_1,trueb)),apply(C,trueb),eblame(k)),apply(I,trueb),eblame(k)) \
&estep1 ife(apply(C,trueb),apply(I,trueb),eblame(k)) \
&estep1 ife(req(k,e_1,trueb),apply(I,trueb),eblame(k)) \
&#text([stuck])
$
#v(1em)
] <t3-predicate-only-stuck>

If we move the handler to apply the whole if else expression, then it should work. If the predicate invokes a checking effect, it installs itself again on top of the whole program, while pushing the current if else checking into a continuation. This is the design of the #T3 translation, as defined in @translation-t3.

#definition(title: [Translation #T3])[
#let hcheck = $kw("H")$
$
T3(e) &= apply(wraps[tau^*], (lambda \_ : unit. e')) "where" compile(type(dot,e,tau),e') \
wraps &= Lambda alpha. med lambda f: unit -> alpha. apply(hcheck, f) \
hcheck &= mu h. handler({effcheck -> lambda tuple(l,tuple(e,v)). lambda k. apply(h,(lambda \_. ife(apply(e,v),apply(k,v),eblame(l))))}, m: s)
$
#v(1em)
] <translation-t3>

Similarly to #T2, @t3-type-safety states that translation #T3 preserves the type up to type conversion. And #T3 also preserves observable semantics as in @t3-observable-semantics-equivalence.

#theorem(numbering: "1.1", title: "T3 Type Preservation")[

  If $type(dot,e,tau)$ and $T3(e) = e'$, then $type(dot,e',tau^*,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <t3-type-safety>

#theorem(numbering: "1.1", title: "T3 Observable Semantics Equivalence")[

  If $T3(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
] <t3-observable-semantics-equivalence>
