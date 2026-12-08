#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.1": *

#import "/models/language.typ": *
#import "/proofs/setup.typ": appendix-theorem, appendix-lemma, proof
#import "/utils.typ": load-bib, no-ref

#show: codly-init.with()
#codly(languages: codly-languages)

#show: no-ref

= Introduction

In software engineering, correctness is crucial but hard to achieve. Correctness is understood as the desired behaviors of a single function or a group of functions, such as a protocol. Programmers often write specifications to describe their desired behaviors. Types and type systems are an example of a specification. However, some behaviors may be outside what type systems can express. Consider a withdrawal function `withdraw(balance, amount)` withdrawing a certain amount from the balance and returning the new balance. Type systems are likely to have trouble expressing that the user's balance is subtracted by the correct amount. For these complex behaviors, programmers often write assertion code inserted at a function's entrance or exit. In the late 1980s, the Eiffel programming language @meyer1992eiffel introduced _contracts_ and pioneered the "Design by Contracts" approach, where a function's entry and exit assertions are expressed using contracts.

A contract is a specification notion for complex runtime behaviors. The most common contract type is a function contract. A function contract replaces function entry/exit assertions with pre-conditions and post-conditions. Their long development has standardized the function contract system, consisting of _flat_, _function_, and _dependent_ contracts. A flat contract is a predicate over values that are static, such as numbers or strings. A function contract gives each argument its own contract and a contract for the function's result. A dependent contract extends a function contract to allow the use of arguments in the result's contract, which is useful to guarantee conformance between the function's output and its inputs. Furthermore, @robert2002contracts introduced contract support for higher-order functions, where functions can be used as arguments. Contracts must always be satisfied, or the execution is stopped and _blame_ is reported. Blames give contracts meaning by reporting the responsible party for the violation.

// In function contracts, blame separates between the party providing the arguments, and the party providing the function. Dependent contract blaming is more tricky because contract calls contract, which makes the party unobvious. Fortunately, @christos2012complete showed how blames for dependent contracts should be implemented.

Using the above contract system, a programmer can write a specification for the withdrawal example, ensuring the balance is correctly withdrawn. The specification is a dependent contract; when the function returns with the new balance, it takes the original balance and amount arguments to validate.

Contract checking resembles an effect. Consider a contract check performed by a third party: the program pauses and sends the value and its contract to the third party for inspection. If the check succeeds, the program continues with the value; otherwise, it stops and reports blame. This interaction separates the request to check a contract from the code that carries out the check, raising a question about the relationship between contracts and effects.

Effect handlers @gordon2013handling provide a way to model this separation. A program invokes an effect operation to request an action, while a handler defines how to respond and whether to resume the program. This suggests that a contract check could be expressed as an effect invocation, with a handler responsible for checking the contract and either returning the value or reporting blame.

// Going a step further, the programmer can implement a banking protocol taking a withdrawal function, for different currency system. By placing a contract over the banking protocol argument, the programmer can still guarantee any withdrawal functions' behavior. In an update, the programmer modifies the function into `withdraw(user,amount)`, where a user object is provided instead of his balance. Now, the programmer wants to ensure only the user object is modified. The contract system discussed thus far cannot express this requirement.

// blame is too big here that we don't use anywhere else

// The basic contract system has difficulties expressing guarantees about effectful code. Programs, more often than not, are effectful by mutation, or exceptions, etc. The contract research community has spent years coming up with different contract systems for each type of effects because the literature then lacked a universal effect system. Recently, [algebraic] effect handlers @gordon2013handling emerged as the universal effect system. Under the context of effect handlers, @cameron2024effectful designed an _effectful contract_ system capable of expressing contracts for effectful code universally, through an introduction of a new contract type: _effect-handler contracts_. Their system can express contracts for mutation, exceptions, protocols ordering, etc., allowing richer contracts to be expressed. In the updated example, the programmer can now write effectful contract(s) storing the original user's balance and use them on function exit, furthermore guarantee mutation against the user's balance only.

== Thesis

This dissertation explores the connection between contract checking and effect handling through two questions: Can a higher-order contract system be implemented using effects and effect handlers while preserving observable semantics? And how far can contract-checking handlers be moved from individual checks toward a single handler around the program?

The first question has an intuitive answer: effect handlers can use functions to perform contract checks. The second is less immediate, because moving handlers away from individual checks changes the context in which checks are handled. This dissertation addresses both questions through the following thesis:

#pad(left: 3em)[
  #emph[
    Higher-order contracts can be translated into effect operations and handlers while preserving observable semantics, with handlers placed at individual checks or moved toward whole-program handling through reinstallation.
  ]
]

== Contributions

We define two formal models of software contracts, #langc, and effect handlers, #lange.
These two models serve as the basis for our contributions:

- Three translations from well-typed #langc programs to #lange. The translations
  produce well-typed #lange programs and preserve the semantics of the source program up to _observable semantics_.
  The translations' properties are formally proven. Executable Redex models
  based on these translations with examples are also given.

- An OCaml implementation based on the translation(s), with examples exploring
  contract behaviors such as Option contracts @christos2013option, Trace contracts
  @cameron2023trace, and Effectful contracts @cameron2024effectful. These examples
  further prove our thesis on the richness of contracts obtained from contract
  checking as effects and effect handlers.

== Organization

The rest of this dissertation is organized as follows. @chapter-background introduces
the #langb language modeled under the PCF language by @gordon1977lcf; the #langc language extending #langb with contracts;
and the #lange language extending #langb into System $F^epsilon$ of @ningning2020effect. @chapter-compiler describes the
analytical process of designing three translations from #langc to #lange, their formal models, and theorems. @chapter-redex provides a description of the executable Redex model of the translations. @chapter-implementation discusses the implementation of selective translations in OCaml. @chapter-implementation-extend extends the OCaml implementation with other contract systems. Finally, @chapter-conclusion gives the final remarks based on the results obtained from our explorations, experiments, and some observations. All formal proofs are provided in the appendices.
