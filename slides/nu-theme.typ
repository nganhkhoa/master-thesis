// Northwestern University theme, built on Touying's university theme.
#import "@preview/touying:0.6.1": *
#import themes.university: *

// Northwestern brand palette.
#let nu-purple = rgb("#4E2A84")
#let nu-purple-dark = rgb("#401F68")
#let nu-purple-60 = rgb("#836EAA")
#let nu-purple-30 = rgb("#B6ACD1")
#let nu-purple-10 = rgb("#E4E0EE")
#let nu-gray = rgb("#716C6B")

#let nu-theme(..args, body) = {
  show: university-theme.with(
    aspect-ratio: "16-9",
    header: self => {
      let subtitle = self.headings.filter(it => it.depth == 2).at(-1, default: heading(level: 2, [])).body
      context {
        let section = utils.current-heading(level: 1)
        if section == none { subtitle } else {
          [#section.body \ #text(size: 0.72em, weight: "regular", subtitle)]
        }
      }
    },
    header-right: [Northwestern University],
    // Keep the header in place while reserving 1.5em more below it for content.
    // Keep the original slide width and use 16:10 for most Zenbook 14 displays.
    config-page(width: 297mm, height: 185.625mm, margin: (top: 3.5em, bottom: 1.25em, x: 2em), header-ascent: 1.5em),
    config-colors(
      primary: nu-purple,
      secondary: nu-purple-60,
      tertiary: nu-purple-dark,
      neutral-lightest: rgb("#ffffff"),
      neutral-darkest: rgb("#1a1a1a"),
    ),
    ..args,
  )
  set text(font: ("Helvetica Neue", "Arial", "Libertinus Serif"), size: 22pt)
  show raw: set text(font: ("Menlo", "DejaVu Sans Mono"), size: 0.9em)
  show strong: set text(fill: nu-purple)
  body
}

// Full-bleed purple title slide.
#let nu-title-slide(..args) = touying-slide-wrapper(self => {
  let info = self.info + args.named()
  self = utils.merge-dicts(
    self,
    config-common(freeze-slide-counter: true),
    config-page(fill: nu-purple, margin: 0em, header: none, footer: none),
  )
  let body = {
    set text(fill: white)
    place(top + left, rect(width: 100%, height: 6pt, fill: nu-purple-30))
    pad(x: 2.2em, top: 2.2em, bottom: 1.4em, stack(
      spacing: 0.9em,
      text(size: 0.8em, tracking: 0.15em, weight: "bold", fill: nu-purple-30, upper(info.institution)),
      v(0.6em),
      text(size: 1.75em, weight: "bold", info.title),
      text(size: 1.05em, fill: nu-purple-10, info.subtitle),
      v(1.2em),
      line(length: 30%, stroke: 2pt + nu-purple-30),
      v(0.3em),
      text(size: 1.05em, weight: "bold", info.author),
      text(size: 0.85em, fill: nu-purple-10, info.extra),
      text(size: 0.85em, fill: nu-purple-30, info.date),
    ))
  }
  touying-slide(self: self, body)
})

#let nu-focus(body) = focus-slide(background-color: nu-purple, body)
#let nu-section-slide = new-section-slide.with(numbered: false)

#let thm(title, body) = block(
  width: 100%,
  inset: (x: 0.8em, y: 0.6em),
  radius: 4pt,
  fill: nu-purple-10,
  stroke: (left: 4pt + nu-purple),
  [#text(weight: "bold", fill: nu-purple, title) \ #body],
)

#let note(body) = block(
  width: 100%,
  inset: (x: 0.8em, y: 0.5em),
  radius: 4pt,
  stroke: 1pt + nu-purple-30,
  body,
)

#let small(body) = text(size: 0.8em, body)
#let muted(body) = text(fill: nu-gray, body)
