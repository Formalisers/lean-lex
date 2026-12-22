/-
  LegalTerms: lean-lex entries for the terms used by the lawlib formalisations of UK, EU,
  Australian and US provisions. One declared meaning each; the `source` field cites the
  provision that gives the term its legal meaning. Entries whose meaning the text leaves to
  a judgement on the facts are `prototype`, honestly ungated; entries that name a quantity or
  rule the lawlib work encodes are formal, anchored on the lawlib declaration that IS the
  definition (lawlib depends on lean-lex, not the reverse, so the anchor is a name, not an import).

  AI-drafted, not yet reviewed. Citations name the provision; the verbatim text is quoted, and
  checked against the official publication, in the lawlib items.
-/
import Formalisers.LeanLex

namespace Formalisers.LeanLex.LegalTerms

private def en (f : String) : Signifier := { lang := "en", form := f }

def dict : Dictionary := {
  name := "legal-terms (UK, EU, AU, US federal, California)"
  entries := [
    -- bedrock
    { id := "calendar-day", signifiers := [en "day"], defKind := .primitive,
      gloss := "a day of the Gregorian calendar; the unit all statutory day counts here use (no business-day reading is assumed)",
      source := "lawlib LawLib.Calendar (Date, daysFromCivil)" },
    { id := "event-time", signifiers := [en "time of an event"], defKind := .primitive,
      gloss := "a point on the calendar at which something happened (becoming aware, delivery, filing); an input, never inferred",
      source := "lawlib items: each takes its trigger date as a parameter" },
    { id := "natural-person", signifiers := [en "individual"], defKind := .primitive,
      gloss := "a human being as a legal subject", source := "bedrock (shared with the kinship pilot's `human`)" },
    -- judgement terms: prototypes, named so they are never silently defined
    { id := "undue-delay", signifiers := [en "undue delay"], defKind := .prototype,
      gloss := "a delay that is not justified on the facts; no numeric rule is claimed",
      source := "Regulation (EU) 2016/679 Art 33(1)" },
    { id := "reasonable-steps", signifiers := [en "reasonable steps"], defKind := .prototype,
      gloss := "steps a reasonable person in the entity's position would take; a judgement",
      source := "Privacy Act 1988 (Cth) s 26WH(2)(b)" },
    { id := "misleading-or-deceptive", signifiers := [en "misleading or deceptive"], defKind := .prototype,
      gloss := "conduct that leads or is likely to lead a person into error; a judgement on the facts",
      source := "Competition and Consumer Act 2010 (Cth) Sch 2 s 18(1)" },
    { id := "undertaking", signifiers := [en "undertaking"], defKind := .prototype,
      gloss := "an economic unit engaged in activity, possibly a group; competition-law notion, not a fixed legal person",
      source := "Regulation (EU) 2016/679 Art 83(4), (5)" },
    { id := "regular-rate", signifiers := [en "regular rate"], defKind := .prototype,
      gloss := "the hourly rate of pay on which overtime is computed; its computation is itself contested",
      source := "29 U.S.C. 207(a)(1), 207(e); California Labor Code 510(a)" },
    { id := "cause-of-action-accrual", signifiers := [en "date the cause of action accrued"], defKind := .prototype,
      gloss := "the date from which a limitation period runs; case law and statute postpone it in some cases",
      source := "Limitation Act 1980 s 5; Cal. Code Civ. Proc. 335.1" },
    { id := "child-consent-age", signifiers := [en "age of digital consent"], defKind := .prototype,
      gloss := "the age from which a child can consent alone to an information society service; differs by jurisdiction",
      source := "GDPR Art 8(1); UK GDPR Art 8(1)" },
    -- formal entries anchored on lawlib declarations
    { id := "short-term-reject-limit", signifiers := [en "time limit for the short-term right to reject"], defKind := .iff,
      leanAnchor := "LawLib.Items.UkCra22.effectiveLimit", refs := ["calendar-day", "event-time"],
      gloss := "last day of the 30 days from the first day after transfer, delivery and installation, shortened for perishables, extendable by agreement",
      source := "Consumer Rights Act 2015 s 22" },
    { id := "employer-minimum-notice", signifiers := [en "minimum notice by an employer"], defKind := .iff,
      leanAnchor := "LawLib.Items.UkEra86.employerMinWeeks", refs := ["calendar-day"],
      gloss := "one week under two years, one week per completed year to twelve years, twelve weeks after",
      source := "Employment Rights Act 1996 s 86(1)" },
    { id := "limitation-simple-contract", signifiers := [en "limitation period for simple contract"], defKind := .iff,
      leanAnchor := "LawLib.Items.UkLim5.lastDay", refs := ["cause-of-action-accrual", "calendar-day"],
      gloss := "six years from accrual, ending on the sixth anniversary",
      source := "Limitation Act 1980 s 5" },
    { id := "breach-notification-window", signifiers := [en "personal data breach notification window"], defKind := .necessary,
      leanAnchor := "LawLib.Items.EuGdprArt33.Compliant", refs := ["undue-delay", "event-time"],
      gloss := "72 hours from awareness where feasible, with reasons if later; necessary conditions only, as 'feasible' and 'undue' are judgements",
      source := "GDPR Art 33(1); UK GDPR Art 33(1)" },
    { id := "gdpr-fine-ceiling", signifiers := [en "ceiling on an administrative fine"], defKind := .iff,
      leanAnchor := "LawLib.Items.EuGdprArt83.WithinCeiling", refs := ["undertaking"],
      gloss := "the higher of a fixed amount and a percentage of worldwide turnover for an undertaking, the fixed amount otherwise",
      source := "GDPR Art 83(4), (5)" },
    { id := "withdrawal-period-last-day", signifiers := [en "last day of the withdrawal period"], defKind := .iff,
      leanAnchor := "LawLib.Items.EuCrdArt9.lastDay", refs := ["calendar-day", "event-time"],
      gloss := "14 days after the start event",
      source := "Directive 2011/83/EU Art 9(1), (2)" },
    { id := "annual-leave-uk", signifiers := [en "statutory annual leave (UK worker)"], defKind := .iff,
      leanAnchor := "LawLib.Items.UkWtr13.entitlementTenthsDays", refs := ["calendar-day"],
      gloss := "4 weeks plus 1.6 weeks, capped at 28 days",
      source := "Working Time Regulations 1998 regs 13, 13A" },
    { id := "au-minimum-notice", signifiers := [en "minimum period of notice (Fair Work)"], defKind := .iff,
      leanAnchor := "LawLib.Items.AuFwa117.minWeeks", refs := ["calendar-day"],
      gloss := "1 to 4 weeks by service, plus 1 week if over 45 with at least 2 years' service",
      source := "Fair Work Act 2009 (Cth) s 117(3)" },
    { id := "federal-minimum-wage", signifiers := [en "federal minimum hourly wage"], defKind := .iff,
      leanAnchor := "LawLib.Items.UsFlsa206.minWageCents", refs := ["calendar-day"],
      gloss := "$5.85, $6.55, then $7.25 an hour in three dated phases",
      source := "29 U.S.C. 206(a)(1)" },
    { id := "california-daily-overtime", signifiers := [en "California daily overtime multiplier"], defKind := .iff,
      leanAnchor := "LawLib.Items.UsCaLab510.minHalfUnits", refs := ["regular-rate"],
      gloss := "1x to 8 hours, 1.5x from 8 to 12, 2x beyond 12; 1.5x then 2x on the seventh day; weekly limb not modelled",
      source := "California Labor Code 510(a)" }
  ]
}

theorem dict_wellFormed : wellFormed dict = true := by decide

/-- Every legal term names its source. -/
def allSourced (d : Dictionary) : Bool := d.entries.all fun e => e.source != ""

theorem dict_allSourced : allSourced dict = true := by decide

/-- Census: 10 formal entries, 7 prototypes (judgement terms), 3 primitives. -/
theorem dict_census : census dict = (10, 7, 3) := by decide

/-- Honest grounding report. The ungrounded set is the 7 prototypes plus the 4 formal entries that
rest on a prototype (a rule that hinges on "undue delay", an "undertaking", the "regular rate" or
an accrual date is formal only up to that judgement). The other 6 formal entries ground out in
the declared primitives. -/
theorem dict_ungrounded :
    ungroundedEntries dict =
      ["undue-delay", "reasonable-steps", "misleading-or-deceptive", "undertaking", "regular-rate",
       "cause-of-action-accrual", "child-consent-age", "limitation-simple-contract",
       "breach-notification-window", "gdpr-fine-ceiling", "california-daily-overtime"] := by decide

end Formalisers.LeanLex.LegalTerms
