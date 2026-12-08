#import "/setup.typ": setupdoc
#show: setupdoc

#import "/models/language.typ": *
#import "/utils.typ": load-bib, no-ref

#import "@preview/great-theorems:0.1.2": great-theorems-init

#import "/proofs/setup.typ": appendix-theorem, appendix-definition, rn

#show: great-theorems-init
// Body statements share the chapter-scoped counter with the appendices.
#let theorem = appendix-theorem.with(numbering: "1.1")
#let definition = appendix-definition.with(numbering: "1.1")

#show: no-ref

#let effdup = $scr("D")$
#let effget = $scr("G")$
#let effset = $scr("S")$

== #lange Language <chapter-effects>

Algebraic effect handlers provide programmers with a universal way to define side-effects, including exceptions, states, and input/output systems. Effects were first defined algebraically by @gordon2003algebraic. A few years later, @gordon2013handling defined handlers to interpret algebraic effects. Since then, effect handlers have been adapted more closely to programming languages with languages such as Frank#footnote(link("https://github.com/frank-lang/frank")) @lukas2020doo and Koka#footnote(link("https://koka-lang.github.io/koka/doc/index.html")) @leijen2017type. Most recently, effect handlers were adopted in OCaml#footnote(link("https://discuss.ocaml.org/t/ocaml-5-0-0-is-out/10974")) following the works of @k2021retrofitting.

Effect invocations are functions with their bodies defined in an in-scope handler. Effects are invoked with a value, similarly to function applications. When the execution reaches an effect invocation, it "looks" upwards for any handler already installed. Only the closest handler is used. Because of this, invoking the same effect in two different scopes may have different interpretations depending on the handler installed. From the handler’s perspective, it "catches" an effect invocation. A nice thing about handlers is that they can "throw" the effect again for upper handlers to catch. Usually effects are named, and handlers "catch" effects by name.

Different naming schemes exist, and in this dissertation, we use the naming scheme used by the Koka language. It is best to illustrate the naming scheme using an example program that has access to the console and wants to read from or write to the console. Programmers can define this as an _effect_ $"Console"$ with two _operations_ $"Read","Write"$. Then, they can write invocations to the operations, not effects. A function calling an operation that is defined in some effect $epsilon$ is said to "_produce an effect $epsilon$_", or "_has an effect $epsilon$_". E.g., a function calling $"Write"$ "produces effect $"Console"$" or "has effect $"Console"$".

Invoking an operation is undefined without any handler installed. Therefore, programmers must manually install a handler in the program, or in the part of the code using the effect. A handler for an effect is a mapping from all operations to their handler functions, ${ "Read" -> f_"read"; "Write" -> f_"write" }$. Assume the function `write_text` writes to the console using the operation $"Write"$. This function is said to perform the $"Console"$ effect and programmers must install a handler for the $"Console"$ effect for this function. Handler installation is omitted here, since it depends on the language's syntax. Readers can imagine that a special syntax is introduced to install a handler onto a function.

Handler functions are called with a continuation. Effect invocations interrupt the current program flow, but they are expected to continue from where they interrupt. For this to work, an effect invocation "packs" the rest of the work [up to the handler] into a _continuation_, and sends it to the handler function together with the invoked value. The handler works with the value, and when it finishes, resumes with the continuation. Usually, the continuation receives a value as the effect result, e.g., reading from the console returns the value read. The continuation captures work up to the handler, not the whole program. A continuation is nothing special but a function, and the handlers can use it in many different ways. They can ignore the continuation to implement early return, or error reporting. They can invoke the continuation more than once, although it is strictly discouraged. They can return the continuation, but it is also strictly discouraged.

Writing programs using effects and effect handlers streamlines the coding process. A module dealing with inputs/outputs can specify an effect $"Process"$ with two operations $"Input","Output"$ and be ignorant of the actual implementation. A different model then defines a handler providing $"Input","Output"$ as file-backed or network-backed or database-backed read/write.

One of the most useful practical uses of effect handlers is as a state encoding mechanism. In a language without mutable boxes, effect handlers can implement them easily.

In the subsequent sections, we give some examples of effect handler usage under the #lange language.

=== Example <effects-example>

In @handler-example-1, a deep handler interprets the operation #effdup by doubling its numeric argument. The operation receives $2$, and the handler resumes the captured continuation with $4$. The continuation $k = lambda y. handle(h, (y + 1), m: d)$ reinstalls $h$ around the remaining computation (i). That computation produces $5$, after which the handler is removed (ii).

The examples in this section suppress lambda type and effect annotations and the type abstractions on handler clauses. Assume that the operation signatures in $Sigma$ allow #effdup to take and return a number, #effget to take unit and return a number, and #effset to take and return a number at the displayed type instantiation. The traces show the corresponding term-level reductions.

#figure(
  stack(
    grid(
      columns: (auto,auto,auto),
      gutter: 1.5em,
      [$h$], [$=$], [${effdup -> lambda v. lambda k. apply(k,(v + v))}$],
    ),
    v(1em),
    grid(
      columns: (2em, auto, 4em),
      align: (left, left, right),
      gutter: 0.5em,

      [],
      [$handle(h, ((apply(perform(effdup, tau: numt), 2)) + 1), m: d)$],
      [],

      [$estep$],
      [$apply(apply((lambda#underline(rgb("2D8DDD"), $v$). lambda#underline(rgb("#7D8DDD"), $k$).
        apply(k,(v + v))),#underline(rgb("2D8DDD"),2)), #underline(rgb("#7D8DDD"),$(lambda y. handle(h, (y + 1), m: d))$))$],
      [(i)],

      [$estep1$],
      [$apply((lambda y. handle(h, (y + 1), m: d)),(2 + 2))$],
      [],

      [$estep1$],
      [$handle(h, 5, m: d)$],
      [(ii)],

      [$estep$],
      [$5$],
      [],
    ),
    v(1em),
  ),
  caption: [Handler in action]
) <handler-example-1>

@handler-example-2 encodes state using the operations _get_ #effget and _set_ #effset. The handled computation returns a function that accepts the current state. The get clause resumes the continuation with the current state as the operation's result and passes that same state to the resumed computation. The set clause resumes with the old state as its result and passes its argument as the new state. Starting from $0$, the example sets the state to $42$, then gets $42$; the computation therefore returns $0 + 42 + 100 = 142$.

Without careful setup, the program might enter a stuck state because the handler removes itself when the execution completes, making the result apply to the state. For example, this program $apply(handle(h,v, m: d) ,s) estep1 apply(v,s)$ gets stuck if $v$ is not callable. There are many ways to resolve this problem. The first approach requires the program's awareness of the state. The programmer explicitly returns a function taking the result and the state but only returns the result. For an expression $e$ that evaluates to $v$ without invoking an operation handled by $h$, the reductions are:

$
apply(handle(h, (apply((lambda x. lambda s. x),e)), m: d), s) estep1 apply(handle(h, (apply((lambda x. lambda s. x),v)), m: d), s) estep1 apply((lambda s. v), s) estep v
$

The second approach is to use _parameterized handlers_ @leijen2017type, which put the state into the handler expression. The third approach is to augment the handler with a special effect $ekw("return")$, which modifies the value before removing the handler. The example @handler-example-2 chooses the first approach, as it keeps the handler semantics simple, although a programmer needs to pay more attention when dealing with handlers receiving arguments.

#figure(
  stack(
    grid(
      columns: (auto,auto,auto),
      gutter: 1.5em,
      [$h$], [$=$], [${effget -> lambda v. lambda k. lambda s. apply(apply(k,s),s); effset -> lambda v. lambda k. lambda s. apply(apply(k,s),v)}$],
    ),
    v(1em),
    grid(
      columns: (2em, auto, 4em),
      align: (left, left, right),
      gutter: 0.5em,

      [],
      [$e = ((apply(perform(effset,tau: numt), 42)) + (apply(perform(effget, tau: numt), unit)) + 100)$],
      [],

      [],
      [$apply((handle(h, (apply((lambda x. lambda s. x),e)), m: d)), 0)$],
      [],

      [$estep1$],
      [$apply(apply(apply((lambda#underline(rgb("2D8DDD"), $v$). lambda#underline(rgb("#7D8DDD"), $k$). lambda#underline(rgb("#987112"), $s$).
        apply(apply(k,s),v)), #underline(rgb("2D8DDD"), 42)), #underline(rgb("#7D8DDD"), $lambda y. handle(h, (apply((lambda x. lambda s. x),(y + (apply(perform(effget, tau: numt), unit)) + 100))), m: d)$)), #underline(rgb("#987112"), 0))$],
      [],

      [$estep1$],
      [$apply(apply((lambda y. handle(h, (apply((lambda x. lambda s. x),(y + (apply(perform(effget, tau: numt), unit)) + 100))), m: d)),0), 42)$],
      [],

      [$estep1$],
      [$apply(handle(h, (apply((lambda x.lambda s. x), ((0 + (apply(perform(effget, tau: numt), unit)) + 100)))), m: d), 42)$],
      [],

      [$estep1$],
      [$apply(handle(h, (apply((lambda x.lambda s. x), 142)), m: d), 42)$],
      [],

      [$estep1$],
      [$apply((lambda s. 142), 42)$],
      [],

      [$estep1$],
      [$142$],
      [],
    ),
    v(1em),
  ),
  caption: [Handler with state]
) <handler-example-2>

=== Language Model

We introduce #lange by extending #langb into System $F^epsilon$ by @ningning2020effect. Because System $F^epsilon$ is based on System $F_omega$, the type system is evolved into a kinded system, with type constructors and effect kinds. By System $F_omega$, the language is equipped with type abstractions $Lambda alpha. v$ and type applications $e[tau]$. Function types are annotated with an effect $epsilon$ showing possible effects during the invocation of the function, $teff(tau_1,epsilon,tau_2)$. We also add recursive functions $mu x. v$ to the language as a value, instead of an expression. We give the full syntax extension in @effects-syntax.

Before discussing handlers, #lange triggers an effect $op$ by invoking $perform(op)$ with an argument, similarly to function application. System $F^epsilon$ only has deep handlers. To deliver a full picture for our translation, we also extend System $F^epsilon$ with shallow handlers. A handler value $handler(h, m:m)$ has a mode $m in {d,s}$ to indicate whether it is deep or shallow. This handler value is typed as a function, and acts as a function waiting for an argument. If $e$ has a $perform(op)$ application, that is $e$ invokes an effect, users write

$apply(handler(h,m:m), (lambda \_ : unit. e))$ to install the handler $h$ when executing $e$.

At runtime, handler expressions turn into handle expressions $handle(h,e,m:m)$ which are responsible for handling effect invocations during execution of $e$. With handler and handle expressions defined, the next step is to define the concrete handler $h$. A handler is a grouped mapping of operations to functions $op -> f$, for example ${"Get" -> f_1; "Set" -> f_2}$ denotes a handler of two operations $"Get"$ and $"Set"$, with their respective handler functions $f_1,f_2$. Each handler should belong to a single effect, for example the $"Get","Set"$ handler belongs to the $"State"$ effect. The list of effects is given by users through $Sigma$, a mapping from effect names to handler operation signature sets. For the $"State"$ effect, $"Get" : tau_"get" in Sigma("State")$ and $"Set" : tau_"set" in Sigma("State")$.

#lange must define the semantics for recursive functions, which were not included in System $F^epsilon$, and handlers. For recursive functions, because $mu x. v$ is a value, it is dormant and reduces on term or type applications. Ignoring types, the rules are as below,

$apply((mu x. v_1),v_2) estepx apply(v_1[x:=mu x. v_1],v_2)$, and

$(mu x. v)[tau] estepx v[x:=mu x. v][tau]$,

Consider this program $handle(h_1, handle(h_2, handle(..., apply(perform(op),v),m:m),m:m),m:m)$, effect perform should be caught by some handler in $h_1,h_2,...$. Assume that $op : tau in Sigma(l)$. If handler $h = {op -> f; ...}$ implements effect $l$, it should catch it. Rewriting the program into,

$E_1[handle(h,E_2[apply(perform(op),v,)], m:m)]$, where $h$ does not appear in $E_2$.

Then if the handler is shallow, it captures the continuation $E_2$, and applies $f$ with $v$ and the continuation $k = lambda x. E_2[x]$,

$E_1[handle(h,E_2[apply(perform(op),v,)], m:s)] estep E_1[apply(apply(f,v),(lambda x. E_2[x]))]$.

If the handler is deep, it captures the continuation $E_2$, and applies $f$ with $v$ and the continuation $k = lambda x. handle(h,E_2[x],m:d)$. By re-installing the handler into the continuation, it satisfies the deep handler semantics,

$E_1[handle(h,E_2[apply(perform(op),v,)], m:d)] estep E_1[apply(apply(f,v),(lambda x. handle(h,E_2[x],m:d)))]$.

To find $h$, we provide a metafunction $bop(E)$ that collects possible operations in the context $E$, and validates it against the operation in the request.

In the typed version, an effect invocation can be polymorphic. An operation $op$ can be invoked with values of different types. Therefore, the syntax is adjusted to allow type specification on perform and during handler reduction, $apply(apply(perform(op), tau), v)$ and $apply(apply(f[tau],v),k)$. Other redexes are inherited from #langb as in #rn("Step-E-Base"). And errors stop the program by truncating the program into an error #rn("Step-E-Error"). Readers can find all reduction rules in @effects-reduction-rules.

Before we discuss the typing judgement for #lange, we define how to annotate effect lists. A function may invoke multiple effects, for example writing to the console (first effect, $"Console"$) and accessing the internet (second effect, $"Network"$). For that reason, $effs("Console","Network")$ denotes the use of two effects. The syntax can be nested; however, it should be considered equivalent to its flattened representation. Moreover, the order of effects is not important.

$effs(l_1,l_2,...,l_n) eq.triple effs(l_1,effs(l_2,effs(...,l_n)))$ and $effs(l_1,l_2) eq.triple effs(l_2,l_1)$.

We use $epsilon$ to denote effect lists, and $mteff$ to denote an empty effect list.

The typing judgement for #lange is defined using $type(Sigma\;Gamma,e,tau,eff:epsilon)$, read as "under effect signature store $Sigma$, and context $Gamma$, expression $e$ has type $tau$ and might produce effects in $epsilon$". An effect signature store is a mapping from effects to sets of operations and their signatures, so that the following is used to annotate that an operation is in the store $"Write" -> tau_"Write" in Sigma("Console")$. However, effect signature store $Sigma$ is known and not modified during the typing process, so we write $type(Gamma,e,tau,eff:epsilon)$ if $Sigma$ is clear from context. While the type is derived, effects are provided as part of the context. Typing a program in #lange starts with $mteff$, $type(dot,e,tau,eff:mteff)$. To validate the effects that may occur during the program, the following expressions are augmented with effects, $lambda^epsilon x : tau. e$, $handler(h,m:m,eff:epsilon)$, $handle(h,e,m:m,eff:epsilon)$, and $perform(op,tau:tau,eff:epsilon)$. Effect annotations are mostly kept, except during a handle expression, where it can add a new effect because a new effect handler is in scope. Handler $h$ has a separate typing judgement, $type(Gamma, m : h, tau, eff:l \| epsilon, type:"ops")$ read as "under context $Gamma$, handler type $m$, the handler $h$ has type $tau$, handles effects $l$ and inherits effects $epsilon$". This judgement can rule out effect $l$ that is handled by the handler $h$. Another typing judgement is used for values, $type(Gamma,e,tau,type:"val")$; this includes normal values as well as $perform(op,tau:tau,eff:epsilon)$ and $handler(h,m:m)$. Because a value cannot invoke effects, this judgement is defined to separate typing of expressions and values.

Most typing rules are trivial; we select the two typing rules for handlers, #rn("T-E-Ops-Deep") and #rn("T-E-Ops-Shallow"), which require some explanations. A handler

$type(Gamma, m : {op_1 -> f_1, ..., op_n -> f_n},tau, eff: l \| epsilon,type:"ops")$

must first have all the $op_i$ defined in $Sigma(l)$. The type of $op_i : forall alpha. tau_1 -> tau_2$ is a polymorphic function between the invoked effect’s value type $tau_1$ and the effect output type $tau_2$. Then a handler function $f_i : forall beta. tau_v -> tau_k -> tau_r$ is also a polymorphic function; as previously shown, it receives three arguments, the type $beta$, the value of type $tau_v$, the continuation of type $tau_k$ and returns a value of type $tau_r$. Unifying them one by one: first, the operation's signature $tau_1 = tau_v$ because it describes the input type to perform; second, $tau_k = tau_2 -> ?$ because the continuation receives the effect output type; third, $tau_k = tau_2 -> tau_r$ because $f$ must invoke $k$ at the last step; therefore, what $k$ returns is what $f$ returns; fourth, the continuation preserves at least the effects $epsilon$. If the handler is typed for a deep handler, the effect of the continuation is $tau_k = teff(tau_1,epsilon,tau_r)$ because the handler is re-installed inside the continuation; therefore, all invocations of effect $l$ are resolved. However, when the handler is typed as shallow, the continuation type is $tau_k = teff(tau_1,effs(l, epsilon),tau_r)$ because the continuation (the rest of the program) can execute the effect $l$. Finally, because $f$ runs code, it must align its effects with the environment, $f : tau_v -> teff(tau_k, epsilon, tau_r)$.

#block(width: 100%, stroke: 0.7pt, inset: 1em, breakable: true)[
#set par(first-line-indent: 0pt, hanging-indent: 0pt)

  *Note.* Readers can argue for the signature for a shallow handler function $f : tau_v -> teff(tau_k,effs(l,epsilon),tau_r)$ when the continuation type is $tau_k = teff(tau_1,effs(l,epsilon),tau_r)$. This breaks the Preservation proof. Because the expression $handle(h,e,m:s)$ preserves the effect, the expression $e$ must effectively resolve the effect of handler $h$. Therefore, the type system limits $f$ to *always* have a handler for the effect again. The handler for the effect must be re-installed, but it can be a different handler:

  $f = Lambda alpha. lambda x. lambda k. handle(h', apply(k,x), m:m)$, where $h'$ is a handler for effect $l$.

  Different type systems may be able to solve this problem. However, designing type systems is not the focus of our thesis.
]

One final remark is that #lange's type system does not allow effect weakening. Therefore, the expression $handle(h,e,m:m)$ requires $e$ to invoke the effect in $h$, or $handler(h,m:m)$ requires application to an effect-invoking function. The rest of the typing rules are in @effects-type-rules.

=== Type Safety <effects-type-safety>

#definition(title: [#lange Well-Typed Expression])[
For a given effect signature store $Sigma$, a #lange expression $e$ is _well-typed_ if $type(Sigma\;Gamma,e,tau,eff:mteff)$ for some context $Gamma$ and type $tau$.
]

#definition(title: [#lange Closed Expression])[
For a given effect signature store $Sigma$, an expression $e$ is _closed_ if $type(Sigma\;dot,e,tau,eff:mteff)$ for some type $tau$.
]

#definition(title: [#lange Program])[
A closed expression is a _program_.
]

Following @ningning2020effect, #lange (with additions to System $F^epsilon$) enjoys type safety through progress and preservation. Preservation also preserves effects in its judgement. Programs are type safe under the empty effect, as in @lange-effects-progress and @lange-effects-preservation.

#theorem(title: [#lange Progress])[

If $type(Sigma\;dot, e_1, tau, eff: mteff)$ then $e_1$ is a value or $e_1 = eblame(p)$ or $e_1 estep e_2$.
] <lange-effects-progress>

#theorem(title: [#lange Preservation])[

If $type(Sigma\;dot, e_1, tau, eff: mteff)$ and $e_1 estep e_2$ then $type(dot, e_2, tau, eff: mteff)$.
] <lange-effects-preservation>

#include "/models/effects.typ"
#include "/models/effects-type-rules.typ"
#include "/models/effects-reduction-rules.typ"

=== Why not Frank?

This section briefly mentions the Frank language @lukas2020doo, which also models effect handlers, and explains why it was not chosen as the basis for #lange.

Frank separates values and computations, which are given different types. Effects are only possible in computations. Frank supports both deep and shallow handlers in its semantics. The distinctive feature of Frank is a _multihandler_, capturing effects from multiple handlers at once.

While Frank is a possible candidate for #lange, we have decided not to adapt from it because its complexities cannot be justified over the simpler model of Koka. Frank is so different from PCF that a translation from #langc to a Frank-inspired language would be much more complicated. Koka, and its formal model System $F^epsilon$, can be extended from PCF#footnote([As per our language definition. It was not specifically mentioned in their work that it extends the PCF. The system extends System $F_omega$.]). Because #langc extends PCF, a conversion between them is comparably simpler. Not only that, OCaml and Koka are quite similar, so a formal model in System $F^epsilon$ can be adapted easily to OCaml, which we have done.
