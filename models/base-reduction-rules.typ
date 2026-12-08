#import "/setup.typ": setup-model
#show: setup-model

#import "@preview/simplebnf:0.1.2": *
#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.1": *
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "@preview/great-theorems:0.1.2": *
#import "@preview/rich-counters:0.2.1": *

#import "language.typ": *

#figure(
  stack(
    grid(
      columns: (auto,auto,auto, auto),
      gutter: 1.5em,
      [$apply(lambda x. e, v)$], [$stepx$], [$e[x:=v]$], [S-App],
      [$ife(trueb, e_1,e_2)$], [$stepx$], [$e_1$], [S-If-True],
      [$ife(falseb, e_1,e_2)$], [$stepx$], [$e_2$], [S-If-False],
      [$injl(tuple(v_1,v_2))$], [$stepx$], [$v_1$], [S-Inj-Left],
      [$injr(tuple(v_1,v_2))$], [$stepx$], [$v_2$], [S-Inj-Right],
      [$v_1 med o med v_2$], [$stepx$], [$delta(o, v_1, v_2)$], [S-Op],
      [], [], grid.cell(colspan: 2)[for $o in {+,-,and,or}$],
      [$iszero(0)$], [$stepx$], [$trueb$], [S-Zero-0],
      [$iszero(n)$], [$stepx$], [$falseb$], [S-Zero-n],
      [], [], grid.cell(colspan: 2)[for $n != 0$],
    ),
    v(2em),
    line(length: 100%),
    v(2em),
    rule-set(
      prooftree(rule(
        name: [Step],
        $e_1 stepx e_2$,
        $E[e_1] step E[e_2]$
      )),
      prooftree(rule(
        name: [Step-Single],
        $e_1 step1 e_1$
      )),
      prooftree(rule(
        name: [Step-Multi],
        $e_1 step e_2$,
        $e_2 step1 e_3$,
        $e_1 step1 e_3$
      )),
    ),
    v(1em),
  ),
  caption: [Reduction Rules for #langb]
) <base-reduction-rules>

