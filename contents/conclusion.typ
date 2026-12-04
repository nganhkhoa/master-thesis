#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/simplebnf:0.1.2": *
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "@preview/great-theorems:0.1.2": great-theorems-init

#import "/models/language.typ": *
#import "/proofs/setup.typ": appendix-theorem, appendix-lemma, appendix-number, proof, rn

#import "/utils.typ": load-bib, no-ref

#show: no-ref

#show: great-theorems-init

#let theorem = appendix-theorem
#let lemma = appendix-lemma

= Conclusion <chapter-conclusion>

== Contract checking as effects

The translations from #langc to #lange show how contract checks can be expressed using effect invocations and handlers. Translation #T1 places a handler at each flat check, maintaining a close correspondence with the source monitor. Translations #T2 and #T3 instead place a handler around the translated program, using deep and shallow handling, respectively. The translations and their accompanying arguments relate source and target behavior under the observable results considered in this thesis. They also expose proof obligations: in particular, the type-preservation argument for the in-place shallow handler requires further attention to the effect of its continuation.

These translations suggest a connection to the study of programming-language expressiveness, but they do not by themselves establish that contracts add no expressive power to a language with effect handlers. @felleisen1991expressive provides a starting point for making such a claim precise, including the requirements placed on a translation and the observations it preserves. The homomorphic translation #T1 matches one of the expressiveness requirements, but a more formal proof is required around contexts of translation. The OCaml implementation's partial support for effectful contracts @cameron2024effectful provides further evidence that expressiveness is likely possible, but does not itself provide a formal proof.

== Toward a centralized handler

Translations #T2 and #T3 move contract checking away from individual check sites by placing a wrapper around the program. This design approaches the idea of a centralized checking component, but it does not establish that a single handler instance remains active throughout execution. In #T2, a deep continuation reinstalls its handler, while predicate evaluation is wrapped separately so that checks within predicates are also handled. In #T3, a shallow handler is consumed when it handles an operation, and the handler clause explicitly reinstalls handling around the rest of the computation. Thus, a single outer entry point does not necessarily imply a single persistent handler instance.

A centralized handler may be useful for coordinating contract checks or maintaining shared contract state, but these translations alone do not establish the properties of such an implementation. An enclosing state handler could provide state across checks for any of the three translations; determining how its scope and interactions with checking handlers affect the semantics remains an avenue for further work.

== Performance concerns

Handler placement and modality may affect the cost of contract checking. In-place handling installs a handler at each flat check, whereas the whole-program translations use wrappers and reinstatement in different ways. Preliminary OCaml measurements of the whole-program handlers found the deep handler faster than the shallow handler for the tested workloads. These measurements are specific to the implementation and experiments; they do not establish a general ranking of the three translations or explain the cause of the difference.

A more complete comparison should measure in-place and whole-program designs under the same conditions, including programs with nested checks and dependent contracts. Handler installation, continuation handling, allocation, and the cost of evaluating predicates may all contribute to the results. Repeated measurements across workloads and implementations are needed before drawing broader conclusions about the performance of shallow and deep handlers.

// == Shallow or Deep handlers

// We introduced three different compilation strategies, two of which use shallow handlers, and one uses deep handlers. It is widely agreed that the use of deep handlers is more useful, because effects might be invoked multiple times. Therefore, having a single handler that automatically re-installs itself after each invocation aligns with how programmers view effects. We analyzed the in-place and whole-program handler placement strategies and see which handler type should we used.

// With an in-place handler, the shallow handler is the better choice. By analyzing the perform site, $handle(h, apply(perform(heffcheck), v), m:m)$ captures the context $E = square.stroked$. Therefore, the continuation is $k_1 = lambda x. handle(h, x)$ for deep handler, and $k_2 = lambda x. x$ for shallow handler. The continuation is invoked with $v$ yields $apply(k_1,v) estep1 v$ and $apply(k_2,v) estep1 v$. The handler disappear immediately, although deep handler may take an extra step for discarding handler with a value. Performance wise, shallow handler is more optimal. To be precise, for each contract executed, the deep handler version takes an extra step. As a result, the reduction step count increments the more contract the program executes.

// For whole-program handlers, we actually have three different wrappers instead of introduced two. The other unmentioned wrapper is similarly to the shallow wrapper it wraps the whole if else clause but using the deep whole-program handler wrapper. Let call them by compiler I (shallow wrapper), II (deep wrapper as introduced), III (deep wrapper as previously described). Tracing their execution on nested checks, dependent contracts or flat contract with contract code, III eventually adds more nested handle frames and produces the most reduction steps. Both I and II preserve strictly a single handle frame on the "top", II's continuation has a handle re-installed but is dormant. Because I is a shallow handler, it does not need extra steps to remove the handler on value continuation and reduces some reduction steps.

// The simulation results cover the in-place shallow variant and the shallow and deep whole-program handler variants. The reduction-step observations above describe the modeled executions and do not establish a general runtime performance bound.

// == Effectful Contracts

// Our formal models can model simple contracts into effects, but it cannot assert any certainty whether it can also model effectful contracts. Effectful contracts requires contracts for two types of effects, main program effects, and contract effects. The effectful contract model manipulates the contracts by installing contract dynamically, which can be a hurdle to model those contracts into effects. Although a simple observation that effectful contracts basically install checks at effect's entry and effect's exit (continuation invocation), we are unsure if such compilation is possible.

// == Practicality

// The OCaml implementation illustrates an application of the formal model, by using attributes to mark contracts, and let the rewritter to resemble the whole-program handler compilation model. The implementation is illustrated by building a Current-Environment-Storage-Continuation (CESK) machine with some important functionalities protected with contracts. With the correct contract usage, we eliminate writing code for malformed cases. Although in the context of OCaml, it does not provide much usefulness compared to pattern matching where every cases are considered.

// == Comparison to Racket

// Racket has chaperones, an opaque proxy over protected value. This proxy maintains the value equality checker, but on usage, runs the contract attached to the value. Our OCaml implementation cannot provide the opaque proxy because we wrap values under [new] lambdas. This is expected, since chaperone are built-in under the language runtime of Racket, and OCaml has no equivalent construction. Regardless of this, we have modeled contracts for boxes and vectors by providing a wrapper struct where methods are functional and contracts are installed onto these functions.

// Racket contracts have no state management built-in. Users want state contracts should either use mutable boxes or the `trace-contract` library. Our OCaml implementation encodes states without extra effort by using handler's state encoding trick through lambdas.

// The above facts do not show that our implementation is superior to Racket's contract system, nor that it is inferior. The two models have their limitations. However, an interesting question arises. What if our implementation supports chaperone, or if Racket supports effects. We think that utilizing the chaperone models, and adopting effects into Racket might provide a better model. Chaperone maintains the object equality, and effects compilation provides contract states without hassle.
