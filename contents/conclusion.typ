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

== Contract checking as an effect is possible

The translations from #langc to #lange show how contract checks can be expressed using effect invocations and handlers. Translation #T1 places a handler at each flat check, maintaining a close correspondence with the source monitor. Translations #T2 and #T3 instead place a handler around the translated program, using deep and shallow handling, respectively. All three translations preserve the type of the source program, at most up to type conversion, and satisfy observable semantics equivalence.

These translations suggest a connection to the study of programming language expressiveness, but they do not by themselves establish that contracts add no expressive power to a language with effect handlers. @felleisen1991expressive provides a framework for the expressiveness claim, but we have not reached it in this thesis. The homomorphic translation #T1 matches one of the expressiveness requirements, but a more formal proof is required around contexts of translation.

The OCaml implementation's partial support for effectful contracts @cameron2024effectful provides further evidence that effect handlers might themselves implement contract systems in a language that has no support for contracts.

== Toward a centralized handler

Translations #T2 and #T3 move contract checking away from individual check sites by placing a wrapper around the program. This design approaches the idea of a centralized checking component, but it does not establish that a single handler instance remains active throughout execution. In #T2, a deep continuation reinstalls its handler, while predicate evaluation is wrapped separately so that checks within predicates are also handled. In #T3, a shallow handler is consumed when it handles an operation, and the handler clause explicitly reinstalls handling around the rest of the computation. Thus, a single outer entry point does not necessarily imply a single persistent handler instance.

A centralized handler may be useful for coordinating contract checks or maintaining shared contract state, but these translations alone do not establish the properties of such an implementation. An enclosing state handler could provide state across checks for any of the three translations; determining how its scope and interactions with checking handlers affect the semantics remains an avenue for further work.

== Performance concerns

Handler placement and its type, deep or shallow, may affect the cost of contract checking. In-place handling installs a handler at each flat check, whereas the whole-program translations use wrappers and reinstatement in different ways. Preliminary OCaml measurements of the #T2 and #T3 translations suggest that using deep handlers is faster than using shallow handlers, at least in OCaml.

A more complete comparison should measure all translation designs under the same conditions, including programs with nested checks and dependent contracts. Different language implementations might affect the result as well.

== Blame as an effect?

From a different perspective, considering blame as a side-effect may open new questions around contracts and effects. Instead of throwing an error, blame can be converted into an effect with a handler capturing the blame. This might allow programmers to set up blame strategies. Two imminent strategies are blame disabling and blame fixing.

- A handler for blame that does nothing ignores the blame process. This might open up translations from Option contracts @christos2013option. For example, the construction $lambda x. handle(h_"bi", apply(f,x))$ that runs the function under a blame-ignoring handler $h_"bi"$ has the same semantics as an option contract over a function.

- A handler for blame that fixes the environment and resumes may suggest a contract fixing mechanism, a contract that knows how to fix itself if it is violated.

These are projections without a definition of blame effects or a contract checking handler. Therefore, blame as an effect remains open for exploration.
