#import "/setup.typ": setup-model
#show: setup-model

#import "@preview/simplebnf:0.1.2": *
#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.1": *
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "@preview/great-theorems:0.1.2": *
#import "@preview/rich-counters:0.2.1": *

#import "language.typ": *

#let lam = [lambda]
#let hdl = [handler]
#let hnd = [handle]
#let prf = [perform]
#let elam = $lambda$
#let mode = $m in {d, s}$

#figure(
  stack(
    grid(
      columns: (auto,auto,auto, auto),
      gutter: 1.5em,
      // [$apply((mu x. v_1),v_2)$], [$estepx$], [$apply(v_1[x:=mu x. v_1],v_2)$], [Step-E-Fix],
      // [$(mu x. v)[tau]$], [$estepx$], [$v[x:=mu x.v][tau]$], [Step-E-TApp-Fix],
      [$(Lambda alpha^k. v)[tau]$], [$estepx$], [$v[alpha:=tau]$], [Step-E-TApp],
      [$apply(handler(h, m: m, eff: epsilon), v)$],[$estepx$],[$handle(h, apply(v,()), m: m, eff: epsilon)$], [Step-E-Handler],
      [$handle(h, v, m: m, eff: epsilon)$],[$estepx$],[$v$], [Step-E-Return],
    ),
    v(2em),
    rule-set(
      prooftree(rule(
        name: [Step-E-Fix],
        $tau = teff(tau_1, epsilon, tau_2)$,
        $apply((mu x : tau . v_1),v_2) estepx apply(v_1[x:=mu x : tau . v_1],v_2)$
      )),
      prooftree(rule(
        name: [Step-E-TApp-Fix],
        $tau_1 = forall alpha^k . tau_3$,
        $(mu x : tau_1 . v)[tau_2] estepx v[x:=mu x : tau_1. v][tau_2]$
      )),
    ),
    v(2em),
    rule-set(
      prooftree(rule(
        name: [Step-E-Perform-Deep],
        $op in.not bop(E) and (op -> f) in h$,
        $op : forall alpha. tau_1 -> tau_2 in Sigma(l)$,
        $k = lambda^epsilon x : tau_2[alpha:=tau] . ehandle(h, E[x], m: d, eff: epsilon)$,
        $ehandle(h, E[eapply(perform(op, tau: tau), v)], m: d, eff: epsilon) quad estepx quad apply(apply(f[tau], v), k)$
      )),
      prooftree(rule(
        name: [Step-E-Perform-Shallow],
        $op in.not bop(E) and (op -> f) in h$,
        $op : forall alpha. tau_1 -> tau_2 in Sigma(l)$,
        $k = lambda^effs(l,epsilon) x : tau_2[alpha:=tau] . E[x]$,
        $ehandle(h, E[eapply(perform(op, tau: tau), v)], m: s, eff: epsilon) quad estepx quad apply(apply(f[tau], v), k)$
      )),
    ),
    v(2em),
    rule-set(
      prooftree(rule(
        name: [Step-E-Error],
        $E != square.stroked$,
        $E[eblame(p)] estep eblame(p)$
      )),
      prooftree(rule(
        name: [Step-E],
        $e_1 estepx e_2$,
        $E[e_1] estep E[e_2]$
      )),
      prooftree(rule(
        name: [Step-E-Base],
        $e_1 stepx e_2$,
        $e_1 estepx e_2$
      )),
    ),
    v(1em),
    rule-set(
      prooftree(rule(
        name: [Step-E-Single],
        $e_1 estep1 e_1$
      )),
      prooftree(rule(
        name: [Step-E-Multi],
        $e_1 estep e_2$,
        $e_2 estep1 e_3$,
        $e_1 estep1 e_3$
      )),
    ),
    v(2em),
    [*Helper functions*],
    v(1em),
    grid(
      columns: (auto,auto,auto),
      gutter: 1.5em,
      [$bop(square.stroked)$], [$=$], [$diameter$],
      [$bop(apply(E,e))$], [$=$], [$bop(E)$],
      [$colon.tri$], [$colon.tri$], [$colon.tri$],
      [$bop(ehandle(h, E, m: m, eff: epsilon))$],[$=$], [$bop(E) union {op | (op -> f) in h}$],
    ),
    v(1em),
  ),
  caption: [Reduction Rules for #lange]
) <effects-reduction-rules>
