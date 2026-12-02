#metadata(none) <thesis-document>

#import "/setup.typ": setupdoc
#show: setupdoc

#import "nuthesis.typ": nuthesis

#import "proofs/setup.typ": *
#import "models/language.typ": langc, lange
#import "utils.typ": load-bib

#import "contents/abstract.typ": abstract
#import "contents/acknowledgements.typ": acknowledgements

#show: nuthesis.with(
  title: "An Exploration of Contract Checking as Effect",
  author: "Anh Khoa Nguyen",
  degree: "MASTER OF SCIENCE",
  field: "Computer Science",
  campus: "EVANSTON, ILLINOIS",
  graduation-month: "December",
  graduation-year: 2026,

  abstract: abstract,
  abbreviations: [
    AST — Abstract Syntax Tree

    I.H. — Induction Hypothesis

    PCF — Programming Computable Functions
  ],

  acknowledgements: acknowledgements,

  // preface: [
  //   This is the preface (optional).
  // ],

  // dedication: [
  //   This is the dedication (optional).
  // ]
)

// ==========================================
// THE BODY OF YOUR THESIS STARTS HERE
// ==========================================

#include "contents/intro.typ"
#include "contents/backgrounds.typ"
#include "contents/compiler.typ"
#include "contents/redex.typ"
#include "contents/implementation.typ"
#include "contents/implementation-extension.typ"
#include "contents/conclusion.typ"

// ==========================================
// REFERENCES & APPENDICES
// ==========================================

#load-bib(main: true)

#set heading(numbering: "A.1")
#counter(heading).update(0)

#include "proofs/base.typ"

#include "proofs/contracts.typ"
#include "proofs/contract-erasure.typ"

#include "proofs/effects.typ"

#include "proofs/compiler-type-preservation.typ"
#include "proofs/compiler-local-deep.typ"
#include "proofs/compiler-deep.typ"
#include "proofs/compiler-shallow.typ"

#include "proofs/compiler-local-shallow.typ"
