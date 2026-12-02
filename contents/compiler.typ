#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/simplebnf:0.1.2": *
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "@preview/great-theorems:0.1.2": great-theorems-init, mathblock

#import "/models/language.typ": *
#import "/proofs/setup.typ": appendix-theorem, appendix-lemma, appendix-number, proof, rn, mathcounter

#import "/utils.typ": load-bib, no-ref

#show: no-ref

#show: great-theorems-init

#let theorem = appendix-theorem
#let lemma = appendix-lemma
#let corollary = mathblock(blocktitle: "Corollary", counter: mathcounter, numbering: "1.1")

= Translating #langc to #lange <chapter-compiler>

This chapter presents three translations from #langc to #lange and their correctness theorems. Each translation turns flat contract checks into effect invocations, while decomposing function and dependent contracts into monitors on arguments and results. Representing checks as effects separates the point where a check is requested from the handler that carries it out. This separation is motivated in part by runtime verification, where a monitor can intercept events from a running program and enforce a checking policy; similarly, a centralized effect handler can intercept contract-checking requests from multiple program locations. The translations differ in where they place these handlers. Function and dependent contracts are decomposed as follows:

$
mon(k,l,j,kappa_1 -> kappa_2,e) &eq.delta apply((lambda f. lambda x. mon(k,l,j,kappa_2, apply(f, mon(l,k,j,kappa_1,x)))), e) \
mon(k,l,j,dep(kappa_1, lambda y. kappa_2),e) &eq.delta apply((lambda f. lambda x. mon(k,l,j,kappa_2[y:=mon(l,j,j,kappa_1,x)], apply(f, mon(l,k,j,kappa_1,x)))), e) \
$

Decomposing contracts follows the semantics of contracts as defined by @robert2002contracts. Function contracts wrap monitor around their arguments, and monitor around the result of the function. Similarly for dependent contract, except the range contract is updated to use a monitor version of their argument. The process is recursive, until contracts are flat contracts. Monitors of flat contract then become effect invocations.

Let's define contract checking effect $heffcheck$ with a single operation $effcheck$. The program after contracts decomposition, consists of only flat contracts. And because flat contracts becomes effect invocation, the only question left is handler placement. The first translation #T1 places handlers where effect invokes, and it can be either shallow or deep. For #T1, we discuss both handler modes and define the in-place compiler using a deep handler. The other two translations try to "pull" handlers away from effect invocation, #T2 uses deep handler, and #T3 uses shallow handler.

Once all three translations are defined, we discussed effectful contract system following the works of @cameron2024effectful, and how can these translations extend to support the effectful contract system.

== Translation #T1 - In-Place Handlers

This section describes the first translation, #T1. The translation first decompose monitors of function and dependent contracts to monitors of flat contracts. Then monitors of flat contracts are converted into a handler over a contract checking effect invocation. This section starts out discussing the effect signature, the handler design. Then the definition of an in-place compiler is given, alongside with its theorem. Finally, the translation rule, and its theorem.

A flat monitor is converted into a direct handler around an effect invocation. For the following preliminary illustration, we use a shallow handler (types omitted); the handler function $f$ and the input to the effect $e_3$ are unknown for now. The formal in-place compiler below uses a deep handler.

$
mon(k,l,j,flat(e_1),e_2) "becomes" handle({ effcheck -> f }, apply(perform(effcheck), e_3), m:m)
$

To decide what $f$ and $e_3$ should be, take a look at traditional contracts semantics for monitor of flat contracts:

$
mon(k,l,j,flat(e),v) eq.delta ife(apply(e,v),v,blame(k,j))
$

The handler function $f$ should have some form closer to the if else expression, that eventually blames the party. The handler only has access to what its given as input $e_3$, and from the semantics, it needs three items: the predicate, the protected value, and the blaming party labels. To pack these three values, tuples can be used. Let the handler be #h1, the conversion looks like the following:

$
mon(k,l,j,flat(e_1),e_2) "becomes" handle(h1, apply(perform(effcheck), tuple(k,tuple(lambda x. apply(e_1,x),e_2))), m:m) \
$

Here $x$ is fresh. The lambda delays evaluation of the predicate expression $e_1$: the source monitor first evaluates the protected expression $e_2$ to a value, and only then evaluates and applies the predicate. In the call-by-value target, placing $e_1$ directly in the operation argument would instead evaluate it before $e_2$, potentially changing divergence or blame. The lambda is a value, so the operation argument evaluates $e_2$ before the handler applies the delayed predicate. For example, if $e_1 = blame(a,j)$ and $e_2 = blame(b,j)$, the source blames $b$; eagerly evaluating the predicate in the target would incorrectly blame $a$.

Following this setup, we first consider the signature for $effcheck$ in $Sigma$:

$
effcheck : forall alpha. tuple(blab, tuple(teff(alpha,eff,boolt),alpha)) -> alpha in Sigma(heffcheck)
$

The operation $effcheck$ takes a tuple of 3 items, party label, the predicate, and the contract checking value. The effect for the predicate $eff$ is unknown at this time, and will be clarify when the rules are discussed. The handler for the effect is:

$
h1 &= {effcheck -> lambda tuple(l,tuple(e,v)). lambda k. ife(apply(e,v),apply(k,v),eblame(l))} \
&#text([where $lambda tuple(l,tuple(e,v))$ deconstructs the value into tuple pattern])
$

This handler has only the operation $effcheck$, where it takes in a tuple $tuple(l,tuple(e,v))$ for $l$ the blame label, $e$ the predicate, and $v$ the protected value. Then it runs the if else expression similarly to how monitor for flat contracts is run. Except, the true branch invoke the continuation $k$ to exit the handler and resume execution.

The analysis above takes us closer to the real definition. It still requires some recursion to ensure the whole program is translated, and that rules for function contracts, and dependent contracts must be discussed.

Formally, we introduce a type-directed compiler judgement $compile(type(Gamma,e,tau),e',m:l)$ reads "under context $Gamma$ expression $e in langc$ derives type $tau$ and compiles into $e' in lange$ using an _in-place handler_". We refer to this compiler as the "in-place compiler". Either shallow handler or deep handler can be used, and choosing any of them affects typing but preserves semantics.

- Using deep handler. Typing rule #rn("T-E-Handle") requires the handler clauses to satisfy #rn("T-E-Ops-Deep"). The typing of the continuation has the "left over" effect not resolved by the handler. Left over effects are empty $mteff$. Then the signature for contract checking effect is $ effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$. At runtime, the captured continuation is $k = lambda x. handle({...},x,m:d)$ because the captured continuation is a hole $square.stroked$. Because the continuation is invoked with a value (call-by-value), $apply(k,v) estepx handle({},v,m:d) estepx v$.

- Using shallow handler. Typing rule #rn("T-E-Handle") requires the handler clauses to satisfy #rn("T-E-Ops-Shallow"). The typing of the continuation has the effect resolved by the handler and "left over" effects. Left over effects are emtpy. Then the signature for contract checking effect is $ effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$. At runtime, the captured continuation is $k = lambda x. x$ because the captured continuation is a hole $square.stroked$. The continuation application reduces $apply(k,v) estepx v$.

Choosing deep handler has single advantage over typing, since it adds no extra effect anywhere, but shallow handler takes less reduction steps#footnote("In real world implementation, deep handlers are faster than shallow handler."). Looking ahead, using shallow handlers produces effects across the program, which under our typing system has no efficient way removing them.

We continue to discuss the in-place compiler _using deep handler_ for flat contracts translation. The compiler compiles flat contracts into effect invocation wrapped with the handler #h1 as in #rn("Compile-InPlace-Flat"). The rules for function contracts #rn("Compile-InPlace-Func") and dependent contracts #rn("Compile-InPlace-Dep") decompose the domain and range contracts and apply them again using a lambda, as described previously. The new lambdas are created using new variables. Newly introduced monitors during decomposition follow the indy semantics of @christos2011correct, and swap their labels.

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

Other compilation rules are homomorphic over $e in langc$, and defined by typing judgement of $type(Gamma,e,tau)$ over $e in langc$. Observe closely, this in-place compiler produces no term with effects. The only place where effect occurs is in the result of flat contract compilation, but it is wrapped under a handler in-place resolving the effect.


@compiler-type-ts-in-place states that types are preserved after in-place compilation, given $tau_1 -> tau_2 eq.delta teff(tau_1,mteff,tau_2)$. <compiler-type-ts-in-place-closed> extends the theorem for closed program.

#theorem(numbering: "1.1", title: "In-Place Compiler Type Preservation")[

  If $compile(type(Gamma,e,tau),e',m:l)$, then $type(Gamma,e',tau,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts-in-place>

#corollary(title: "Closed-Program In-Place Compiler Type Preservation")[

  If $compile(type(dot,e,tau),e',m:l)$, then $type(dot,e',tau,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,mteff,boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts-in-place-closed>


Our first translation $T1 in langc e times lange e$ follows immediately from the in-place compiler for any well-typed source program.

#figure(caption: [Translation #T1])[
$
T1(e) = e' "where" compile(type(dot,e,tau),e',m:l)
$
] <translation-t1>

Because the in-place compiler preserves type, the translation #T1 preserves type as well. Translation #T1 also preserves semantics based on observable semantics. If the source program evaluates to a boolean, the translated program(s) also evaluates to the same boolean. If the source program evaluates to a blame at party $k$, the translated program(s) evaluates to an error with the same label $k$. For this observable semantics, we define result $r in langc$ and its equivalence result in $rel(r) in lange$ in @observable-semantics.

#figure(caption: [Observable result])[
Let $r = b | blame(k,j)$, and $rel(r)$ defined as:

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

// === Translation #T1s - with shallow handlers

// As previously mentioned, using deep handlers add a few more step for each contract checking effect. However, because the type system is too strict on effect typing, the in-place compiler using shallow handlers adds effect without an easy way of removing them. Therefore, we provide a semantic equivalence proof for this translation and assume the translation is untyped.

=== No-Handler Compiler

Translation #T1 establishes a direct correspondence between contract monitors and in-place handlers, but each flat check installs its own handler. Since these handlers have the same structure, we can ask whether contract checks can instead be intercepted by a single, centralized handler. This question is loosely motivated by runtime verification, where a monitoring component observes events from a running program and applies a checking policy. Handler placement may also affect performance, for example by changing how often handlers are installed or reinstated, so exploring alternative designs is worthwhile. Moving the handler away from each check, however, weakens the direct structural correspondence between a source monitor and its translation and requires care to preserve the behavior of checks. As a step toward studying centralized handling, we first define a compiler that emits contract-checking effects without installing handlers.

We define another type-directed compiler judgement $compile(type(Gamma,e,tau),e')$ reads "under context $Gamma$ expression $e in langc$ derives type $tau$ and compiles into $e' in lange$ without installing handler". We refer to this compiler as "no-handler compiler". Flat contract compilation rule is adjusted from the in-place compiler to remove the handler installation as in #rn("Compile-NoH-Flat"). Rules #rn("Compile-NoH-Func") and #rn("Compile-NoH-Dep") both mirror the in-place compiler. Because this compiler produces extra effect. The compiled output can only be type-able if it declares effects $effs(heffcheck)$ into lambdas as in #rn("Compile-NoH-Lambda"). This is a lazy effort compilation, but typing in #lange allows.

Lambdas are added with effects, $effs(heffcheck)$, it is required that some function types are also added the effects. Types from #langc moves into #lange must be modified. Finding the correct function that required changing during compilation is hard, therefore the compiler performs type conversion for every type migration. The type conversion is defined using operator $dot^*$ over types $tau in langc$ that converts into $tau in lange$. The operator is also used for context $Gamma$ as well, where every bindings' types are converted. In short this is a recursive function over types, where $(tau_1 -> tau_2)^* eq.delta teff(tau_1^*,effs(heffcheck),tau_2^*)$ is the only important rule adding functions with effects $effs(heffcheck)$. The full type conversion rules are defined in @type-conversion.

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

@compiler-type-ts states that the no-handler compiler preserves type up to type conversion, and type checks over effect $effs(heffcheck)$. Compiled program [from no-handler compiler] should be typed under the new effect signature. This updated signature says that the predicate can invoke contract checking effect. As in the in-place compiler, the fresh lambda delays evaluation of the predicate expression until after the protected expression has evaluated; its latent effect accounts for checks performed while evaluating or applying that predicate.

$
effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)
$

#theorem(numbering: "1.1", title: "No-Handler Compiler Type Preservation")[

  If $compile(type(Gamma,e,tau),e')$, then $type(Gamma,e',tau^*,eff:effs(heffcheck))$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts>

#corollary(title: "Closed-Program No-Handler Compiler Type Preservation")[

  If $compile(type(dot,e,tau),e')$, then $type(dot,e',tau,eff:effs(heffcheck))$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <compiler-type-ts-closed>

The next section is an analysis why placing handler over the whole program is not straightforward. Then subsequent sections introduce translation #T2 and #T3.

== Case Analysis - Moving Handler out

Using the handler in #T1 and placing it over the whole program cannot work with dependent contracts. @naive-handler-stuck illustrates an example where a source program using dependent contract, compiled using the no-handler compiler and wrap the whole program under the #h1 handler of #T1. The handler semantics is chosen as deep to re-install the after every check.

The displayed reductions retain the compiler’s fresh lambdas around predicates. In particular, the range predicate delays the dependent check until the handler applies it.

The execution stucks because dependent contract invokes a contract checking effect without a handler. On dependent contract range contract checking, it is under a handler context. The handler is now pushed into the continuation. Therefore, a contract checking under a handler context has no handler.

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

After obtaining the compiled expression from no-handler compiler, it needs to add a handler. Previously, the problem was that the predicate invokes the effect again without a handler because the original handler was moved into the continuation. It motivates to build a handler that install a handler at the predicate again.

$
{ effcheck -> lambda alpha. lambda tuple(l,tuple(e,v)). lambda k. ife(apply(handler(?), lambda \_. apply(e,v)), apply(k,v), eblame(l))}
$

The handler at the predicate should be itself again. Fortunately, #lange has recursive functions, which we can use to build recursive handlers. In @translation-t2, the translation #T2 wraps the no-handler compiled program under a recursive wrapper $wrapd$ that installs a handler $h_w$. Handler $h_w$ uses the wrapper on the predicate to install the handler again. The wrapper takes in a delayed function, so that it can install the handler, and that applies to the predicate application as well. It is polymorphic, because the the wrapper at predicate returns a boolean, while the wrapper at the no-handler compiled program returns whatever type the source program is, with type conversion.

#figure(caption: [Translation #T2])[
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

@t2-observable-semantics-equivalence states that the semantics between the source program and translated program are equivalence up to observable semantics, previously defined in @observable-semantics.

#theorem(numbering: "1.1", title: "T2 Observable Semantics Equivalence")[

  If $T2(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
] <t2-observable-semantics-equivalence>


== Translation #T3 - Whole-Program Shallow Handler

Previous section uses a deep handler. This section applies the same idea, but uses a shallow handler.

The first thing to do is to adapt the translation #T2 wrapper into using a shallow handler. Unfortunately, this does not work as shown in the example on @t3-predicate-only-stuck. The source program is a monitor of a flat contract with a predicate performing two flat contract checks. The figure retains the fresh predicate lambdas introduced by the compiler. When the handler is placed at the predicate, it go through the first check without problem, and remove itself. Then the second check has no handler, and the program stucks.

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

#figure(caption: [Translation #T3])[
#let hcheck = $kw("H")$
$
T3(e) &= apply(wraps[tau^*], (lambda \_ : unit. e')) "where" compile(type(dot,e,tau),e') \
wraps &= Lambda alpha. med lambda f: unit -> alpha. apply(hcheck, f) \
hcheck &= mu h. handler({effcheck -> lambda tuple(l,tuple(e,v)). lambda k. apply(h,(lambda \_. ife(apply(e,v),apply(k,v),eblame(l))))}, m: s)
$
#v(1em)
] <translation-t3>

Similarly to #T2, @t3-type-safety states that translation #T3 preserves the type up to type conversion.

#theorem(numbering: "1.1", title: "T3 Type Preservation")[

  If $type(dot,e,tau)$ and $T3(e) = e'$, then $type(dot,e',tau^*,eff:mteff)$.

  With $effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)$
] <t3-type-safety>

Similarly to #T2, @t3-observable-semantics-equivalence states translation #T3 has observable semantics equivalence.

#theorem(numbering: "1.1", title: "T3 Observable Semantics Equivalence")[

  If $T3(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
] <t3-observable-semantics-equivalence>




// From the analysis, we have two compilation rule #rn("C-in-place"), for compilation with in-place handlers, and #rn("C-whole-program"), for compilation with a whole-program handler. Formally they are defined using the following judgements:

// - $compile(type(Gamma,e,tau),e',m:l)$ for compilation with in-place handlers
// - $compile(type(Gamma,e,tau),e')$ for compilation with a whole-program handler

// The compilation rule $compile(type(Gamma,e,tau),e')$ is read as "under environment $Gamma$, expression $e in langc$ has type $tau$ can be compiled into $e' in lange$ using whole-program handler", and similarly for $compile(type(Gamma,e,tau),e',m:l)$ but using in-place handlers. Both compilers are recursive and homomorphic over expression $e in langc$. The compilers are defined using a type-directed compilation because we compile from typed $langc$ to typed $lange$. The only difference between the two compilation rules is the flat contract compilation. Where the in-place handlers compiler place the handler at effect perform site, and whole-program handler does not. For flat contract, we pick a pre-defined effect $heffcheck$ with an operation $effcheck$ that is defined in $Sigma$ during type checking the target program as:

// $
// effcheck : forall alpha. tuple(blab, tuple(teff(alpha,effs(heffcheck),boolt),alpha)) -> alpha in Sigma(heffcheck)
// $

// Function contract compilation rule #rn("Compile-Func") for $mon(k,l,j,kappa_1 -> kappa_2, e)$ is padded into a lambda function applied with compiled $e$, to preserve the evaluation ordering. Similarly for dependent contract compilation rule #rn("Compile-Dep") for $mon(k,l,j,dep(kappa_1, lambda y. kappa_2), e)$, but it must carefully resolve the dependent argument. Both of these rules require fresh variables which are picked such that it does not match free variables appear in the to-be-compiled expression. The compilations assume effects $effs(heffcheck)$ for all lambdas, handlers, and performs. This is done through a type conversion, $tau^*$, defined in @type-conversion. The compilation rules for contracts are provided in @compiler-rules, other rules are omitted and assumed through recursiveness and homomorphic over expression $e in langc$.

// We define three translations from well-typed #langc to #lange. Translation $rn("T1")$ uses in-place handlers. Translations $rn("T2")$ and $rn("T3")$ use whole-program compilation followed by a deep or shallow handler wrapper, respectively. The guarantees of these translations are stated below.

// #let wrapd = $kw("wrap")_d$
// #let wraps = $kw("wrap")_s$

// #figure(caption: [Translation from well-typed #langc to #lange])[

// $
// rn("T1")(e) &= e' &&"where" compile(type(dot,e,tau),e',m:l) \
// rn("T2")(e) &= apply(wrapd[tau^*], (lambda \_ : unit. e')) &&"where" compile(type(dot,e,tau),e') \
// rn("T3")(e) &= apply(wraps[tau^*], (lambda \_ : unit. e')) &&"where" compile(type(dot,e,tau),e') \
// $

// $
// #let hc = $effs(heffcheck)$
// #let hcheck = $kw("H")$

// wrapd = & mu w : forall alpha. teff((teff(unit,hc,alpha)),mteff,alpha). Lambda alpha. lambda f : teff(unit,hc,alpha). apply(handler(h_w, m: d), f) \
// h_w = & {effcheck -> Lambda beta. lambda tuple(l,tuple(e,v)). lambda k : teff(beta,mteff,alpha). ife(apply(w[boolt], (lambda \_ : unit. apply(e,v))),apply(k,v),eblame(l))} \
// wraps = & Lambda alpha. med lambda f: unit -> alpha. apply(hcheck, f) \
// hcheck = & mu h. handler({effcheck -> lambda tuple(l,tuple(e,v)). lambda k. apply(h,(lambda \_. ife(apply(e,v),apply(k,v),eblame(l))))}, m: s)
// $
// ] <translations>


// #include "/models/compiler.typ"


// == Compiler Guarantees

// === Compiler type equivalence

// The compiler should preserve the type up to equivalence of $tau^*$. The in-place handler compiler produces expression with no effect because the flat contract has a handler. The whole-program handler compiler produces expression with a effect $heffcheck$. As a corollary, this applies for closed-program compilation as well.

// #let tc(t) = $#t^*$
// #let hc = $effs(heffcheck)$

// #theorem(numbering: "1.1", title: "Whole-Program Compiler Type Equivalence")[

//   If $compile(type(Gamma,e,tau),e')$, then $type(tc(Gamma),e',tc(tau),eff:hc)$.
// ] <compiler-type-ts-preservation>

// #corollary(title: "Closed-Program Whole-Program Compiler Type Equivalence")[

//   If $compile(type(dot,e,tau),e')$, then $type(dot,e',tc(tau),eff:hc)$.
// ] <compiler-type-ts-closed>

// === Translation type safety

// From the compiler equivalence theorems, translation from a well-typed source program produces a well-typed target program. This follows directly from the in-place compiler theorem for $rn("T1")$, and from the whole-program compiler theorem and the typing of $wrapd$ and $wraps$ for $rn("T2")$ and $rn("T3")$, respectively.

// #theorem(numbering: "1.1", title: "T1 Type Safety")[
//   If $type(dot,e,tau)$ and $rn("T1")(e) = e'$, then $type(dot,e',tc(tau),eff:mteff)$.
// ] <t1-type-preservation>

// #theorem(numbering: "1.1", title: "T2 Type Safety")[
//   If $type(dot,e,tau)$ and $rn("T2")(e) = e'$, then $type(dot,e',tc(tau),eff:mteff)$.
// ] <t2-type-preservation>

// #theorem(numbering: "1.1", title: "T3 Type Safety")[
//   If $type(dot,e,tau)$ and $rn("T3")(e) = e'$, then $type(dot,e',tc(tau),eff:mteff)$.
// ] <t3-type-safety>

// === Translation equivalence

// #let rel(e) = $accent(#e, tilde)$
// Let $r = b | blame(k,j)$, and $rel(r)$ defined as:

// $
// rel(r) = cases(
//   b "if" r = b,
//   eblame(k) "if" r = blame(k,j),
// )
// $

// From the perspective of observational equivalence, all three translation preserve semantics if the well-type source program evaluates to a boolean or a blame. If the source program evaluates to a boolean, the translated program(s) also evaluates to the same boolean. If the source program evaluates to a blame at party $k$, the translated program(s) evaluates to an error with the same label $k$.

// #theorem(numbering: "1.1", title: "T1 Equivalence")[
//   If $rn("T1")(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
// ] <t1-observable-semantics-equivalence>

// #theorem(numbering: "1.1", title: "T2 Equivalence")[
//   If $rn("T2")(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
// ] <t2-observable-semantics-equivalence>

// #theorem(numbering: "1.1", title: "T3 Equivalence")[
//   If $rn("T3")(e) = e'$ and $e cstep1 r$, then $e' estep1 rel(r)$.
// ] <t3-observable-semantics-equivalence>

// == Contracts Hijacking (and Option Contracts)

// #let option(kappa,e) = $ckw("option")(#kappa,#e)$
// #let optionv(k,l,j,kappa,e) = $ckw("O")^(#k,#l)_#j (#kappa,#e)$
// #let exercise(o) = $ckw("exercise")(#o)$

// @christos2013option defined option contracts. A value attached with an option contract is dormant, unless it is being forced to execute. The option contract, $option(dep(kappa_1,lambda x. kappa_2),e)$, is two-phase validation when applied under the monitor. First the monitor ensures the value matches some preliminary checking $e$. Once the preliminary check completes, it converts to an option check value, $optionv(k,l,j,kappa,v)$. This option check value acts as a faded monitor. Only when it is being forced, would it become a working monitor and starts checking contracts,

// $exercise(optionv(k,l,j,kappa,v)) cstep mon(k,l,j,kappa,v)$

// Our translation, using whole-program handler, can simulate to some extend of option contracts. Users can provide a different handler scope inside the program, alternating the contract execution policy. Immediately, a do-nothing handler ${effcheck -> Lambda alpha. lambda x. lambda k. apply(k,x)}$ simulates optional contract checking. However, this approach changes the environment, rather than a monitor wrapper over the object. Consider the program where an option contract protected function $mon(k,l,j,option(kappa_f, "tester"),f)$ applied with and use a non-optional contract protected function $mon(m,n,o,kappa_g,g)$. Without forcing optional contract, contracts in $g$ still executes. However, if we adapt to using handlers, the whole environment around the application is modified, and contracts in $g$ is skipped.

// This intercepting handler is best described as contract hijacking. It allows users to change the logic of contract checking dynamically. While disabling contract checking relaxes the runtime contrains, it also raises some security concerns to users disabling checks to critical code segments.

// == States (and Trace Contracts) <compiler-formal-states>

// === Trace Contracts

// #let trace(v_1,v_2) = $ckw("tr") #v_1 med #v_2$
// #let co(alpha,v) = $ckw("co") #alpha med #v$

// @cameron2023trace describes a novel contract type that deals with states. A trace contract $trace(v_b,v_p)$ has an initializer $v_b$, and a predicate $v_p$. The initializer takes a collector $co(alpha,v_p)$ and returns a contract. The idea is that $v_b$ is the contract of the protected value, but because it requires a collector, it must receives the collector to bind it in the contract scope. The collector itself is a contract that runs every input against the predicate $v_p$. The collector is generated on-the-fly during monitor execution,

// $mon(k,l,j,trace(v_b,v_p),e) cstep mon(k,l,j,apply(v_b,(co(alpha,v_p))),e)$, where $alpha$ is a new address.

// With the collector, when the monitor is used/applied with an argument, it is added into the colletor. Then the predicate checks the collector list,

// $apply(mon(k,l,j,co(alpha,v_p),f),v) cstep apply(mon(k,l,j,apply(v_p,("add!" alpha med v)),f),v)$,

// where $("add!" alpha med v) cstep alpha$, and updates the global list with $alpha |-> v$

// During run-time, a global list of addresses is maintained. It is repsonsible for the generation of $alpha$ address each time the collector is created. Using this global list, predicate trace contract predicate $v_p$ can access previous contracts invoked values.

// === States and Trace Contracts Adaptation

// All translations are capable of encoding states by providing them a states handler. This handler, with get and set operations for each states, is initialized with the initial values for each state. Different states are supported through lambdas encoding or tuples. @states-handler demonstrates a states handler for two different states value, with a wrapper that takes in the translated program. The handler is deep to allow multiple calls into the states handler, if shallow handler is used, then use the recursive form like #wraps handler.

// #figure(caption: [States handler])[
//   $
//   H &= handler(h_s, m: d) \
//   h_s(effstateget^1) &= lambda u. lambda k. lambda s_1. lambda s_2.
//     apply(apply(k,s_1),s_1) \
//   h_s(effstateset^1) &= lambda s'_1. lambda k. lambda s_1. lambda s_2.
//     apply(apply(k,s'_1),s'_1) \
//   h_s(effstateget^2) &= lambda u. lambda k. lambda s_1. lambda s_2.
//     apply(apply(k,s_2),s_2) \
//   h_s(effstateset^2) &= lambda s'_2. lambda k. lambda s_1. lambda s_2.
//     apply(apply(k,s'_2),s'_2) \

//   e & "is source program in" langc \
//   e' &= rn("T1")(e) "or" rn("T2")(e) "or" rn("T3")(e) \


//   kw("wrap") &= lambda f. apply(apply(apply(H,(lambda \_. apply((lambda r. lambda s_1. lambda s_2. r),f))),s_1),s_2)
//   $
// ] <states-handler>

// The state handler can be attached into the #wraps handler. Because the the translation #rn("T3") is neatly placed under a handler across the program invocation, states handler can be merged into contract checking handler as in @shallow-state-handler.

// #figure(caption: [States handler merged in #rn("T3")])[
//   $
//   H &= mu H. handler(h_s, m: s) \
//   h_s(effcheck) &= lambda tuple(l,tuple(p,v)). lambda k. lambda s.
//     apply(apply(H,(lambda \_. ife(apply(p,v),apply(k,v),eblame(l)))),s) \
//   h_s(effstateget) &= lambda u. lambda k. lambda s.
//     apply(apply(H,lambda \_. apply(k,s)),s) \
//   h_s(effstateset) &= lambda s'. lambda k. lambda s.
//     apply(apply(H,lambda \_. apply(k,s')),s'). \
//   kw("wrap")_s &= lambda f. apply(apply(H,(lambda \_. apply((lambda r. lambda s. r),f))),s)
//   $
// ] <shallow-state-handler>

// Because the formal model by @cameron2023trace is un-typed with first-class contracts, we can only give a suggestion how one should adapt trace contracts into the states handler. For each trace contract $trace(v_b,v_p)$, a new state is defined with an identifier. Contract constructor is not needed anymore since the state is created before the program run. The predicate $v_p$ is invoked on each function's input can obtain the state through get operation, and set the new state using set operation of the given state.

// It is suggestive that one moves away from trace contracts, and introduce their own state contract that is easier for compilation. Our OCaml implementation, in @chapter-implementation, does exactly this.

// == Effectful Contracts

// === Effectful Software Contracts

// #let coneff(kappa_1,kappa_2) = $#kappa_1 gt.closed #kappa_2$

// @cameron2024effectful shows how contracts should be updated to integrate them into effect handlers languages. They classify these four terms, of which three of them are added to build the Effectful Contracts system:

// - *Main-Effect Handlers* which is the effect handler for _program_ code,
// - *Main-Effect Contracts* which is the contract system for _program_ code's effects,
// - *Contract-Effect Handlers* which is the effect handler for _contract_ code,
// - *Contract-Effect Contracts* which is the contract system for _contract_ code,

// Main-Effect Handlers is the normal effect handler system that #lange has provided. The other three extensions are explained below.

// *Main-Effect Contracts* $coneff(kappa_1,kappa_2)$ inserts monitors around the effect invocation, guarding the invocation of an effect by the main program,

// $
// handle(h, mon(k,l,j,coneff(kappa_1,kappa_2),E[apply(perform(op),v)]), m:d) \
// quad cstep apply(apply(f,mon(k,l,j,kappa_1,v)),(lambda x. handle(h,E[mon(l,k,j,kappa_2,x)],m:d))), \
// #text[where $op -> f in h$]
// $

// As can be seen, the handler body $f$ is invoked with a monitor protected value, and the continuation protects the result of the handler. However, this only cares for one monitor. Generalized, users can write programs with nested effectful contracts,

// $mon(k,l,j,coneff(kappa_1,kappa_2), mon(m,n,o,coneff(kappa_3,kappa_4), v))$.

// During effect perform, all contracts will be merged, so the effect's input is protected with $mon(l,k,j,kappa_1,mon(n,m,o,kappa_3,v))$, and similarly for the effect's result. The reduction rule above assumes all effects are intercepted the same, which is not desired. The reduction can be extended to include effect filtering, either by marking monitor with allowed effects, or contracts bind the effect when called. Regardless, this requires effect name as a value.

// *Contract-Effect Handler* provides handlers for contract code's effect. Their argument was that effects invoked by the program code and the contract code must be non-inteference. Their solution is to create a new handler semantics, $handle(h, eff:lozenge.stroked,e)$, for contracts that only contract code can execute.

// *Contract-Effect Contracts* provides an automatic to install handlers without writing the handler. This is embedded as a contract type, $lozenge.stroked h in kappa$. They allow conjuction of contracts with this, $kappa inter.sq lozenge.stroked h$ and during runtime, the corresponding Contract-Effect Handler $handle(h, eff:lozenge.stroked, dot)$ is created.

// === Main-Effect Contracts Adaptation

// Our translation can be extended to provide Main-Effect Contracts. Assumed that effectful contract $mon(k,l,j,coneff(kappa_1,kappa_2),e)$, and other monitor expressions are added directly to $lange$, now protected expression $e$ can invoke effects. First, let $kappa_1,kappa_2$ are contracts that perform no effects, so only main program code can perform effects. Then, the translation for effectful contract is to create a new scoped handler over $e$. The below should describe our translation idea without focusing on typing.

// #rule-set(
//   prooftree(rule(
//     name: [Compile-Effectful-Contract],
//     $I = mon(k,l,j,kappa_1,x)$,
//     $O = mon(k,l,j,kappa_2,apply(perform(op),I))$,
//     $compile(type(Gamma\,x,O,tau_2), K)$,
//     $h = { op -> Lambda alpha. lambda x. lambda k. apply(k,K) }$,
//     $compile(type(Gamma,e_1,tau_1),e_2)$,
//     $compile(type(Gamma,mon(k,l,j,coneff(kappa_1,kappa_2),e_1),tau_1), handle(h,e_2,m:d))$,
//   ))
// )

// This compiler ensures that if we have nested effectful contracts, they will be invoked and the above handler(s) catchs. Of course, the main effect handler remains at the top. The checking order for input is inside-to-outside, and for output is outside-to-inside. Because the checking is subsequent, there should be no difference in semantics. However, this remains a suggestion without any proof.

// === Contract-Handler Contracts Adaptation

// Contract-Effect Handlers and Contract-Handler Contracts are tricky to implement into our translation(s). These two pieces support contracts interaction, by using state-encoding handler. Because this handler is accessible to the contract code only, and it is generated during runtime, contracts can have different scope to access states. If scoping is not important, global state(s) can be used, as per trace contract adaptation, translation #rn("T3") has already supported contract interaction.

// // #figure(caption: "Shallow check handler with contract-controlled state outside handler")[
// //   $
// //   H_1 &= mu H. handler(h_1, m: s) \
// //   H_2 &= mu H. handler(h_2, m: d) \
// //   h_1(effcheck) &= lambda tuple(l,tuple(p,v)). lambda k.
// //     apply(H,(lambda \_. ife(apply(p,v),apply(k,v),eblame(l)))) \
// //   h_2(effstateget) &= lambda u. lambda k. lambda s.
// //     apply(apply(H,lambda \_. apply(k,s)),s) \
// //   h_2(effstateset) &= lambda s'. lambda k. lambda s.
// //     apply(apply(H,lambda \_. apply(k,s')),s'). \
// //   kw("wrap")_s &= lambda f. apply(apply(H_2,(apply(H_1,lambda \_. f))),s)
// //   $
// // ] <shallow-state-handler-2>

// However, if contract scoping is preferred, adapting this new contract type is not straightforward. If we look closely, wrappers $wrapd,wraps$ can appear in the program at many places, if we do not care about sharing states. Then, Contract-Handler Contracts can install a new handler scope, with the wrappers to handle contract checking. Doing it this way separates the checking of contract, and contract effect states. Following the semantics of Contract-Handler Contracts, the protected value must be a _function accepting one argument_. The following compilation should be suffice:

// #rule-set(
//   prooftree(rule(
//     name: [Compile-ContractHandler],
//     $compile(type(Gamma,e,tau_1 -> tau_2),e')$,
//     $compile(type(Gamma,h,tau_h),h')$,
//     $compile(type(Gamma,mon(k,l,j,lozenge.stroked h,e),tau_1 -> tau_2), apply((lambda f : tau_1 -> tau_2. lambda x : tau_1. apply(h',(lambda \_. wraps (lambda \_. apply(f,x))))), e'))$,
//   ))
// )

// Where $compile(type(Gamma,h,tau_h),h')$ compiles the handler functions because they may contain monitors. The compiled program still need to be wrapped under $wrapd$ or $wraps$. During runtime, the contracts' effects are handled under the contract handler scope. Because $wraps (lambda \_. apply(f,x))$ returns a value (or blame), the contract handler is removed on completion.

// === Adaption conclusion

// These are suggestive compilations/adaptions of Effectful Software Contracts. While the adaptations of Main-Effect Contracts, and Contract-Handler Contracts adaptions are reasonable, we have not proven their semantics equivalence compared to the original semantics. However, in @chapter-implementation, we show that our #rn("T3") translation with support for Main-Effect Contracts, and using the global state is sufficient to implement the capabilities mentioned by @cameron2024effectful: #rn("ALLOW CALL"), #rn("EXCEPTION"), #rn("FRAMING"), #rn("GHOST STATE"), #rn("MUST CALL"), #rn("NON-REENTRANCE"), #rn("PURE"), #rn("RESTRICTED EFFECTS"), #rn("TERMINATION"), and #rn("UNION CONTRACTS").
