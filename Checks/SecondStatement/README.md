# PM's statements, written a second time

[docs/VERIFICATION.md](../../docs/VERIFICATION.md#the-statements-written-twice) says what this comparison shows and what it
does not.

**Who wrote what.** The files in `Theirs/` were written by another AI model, not of the maker of the one that wrote the
library, the comparison and the proofs in `ByHand.lean`. Both are AI models. No person has gone through the statements of
either side one by one.

**From which text.** The other model worked from the formulas of Project Gutenberg's eBook #78050 (Volume I, 1910), which the
comments in `Theirs/` quote. For all chapters but ✱72 and ✱73 it also used a list of 107 slips in that text. The list is ours:
we made it from images of the printed pages. Where it corrects a formula, the other model could take our reading of the print
from it. It names 59 of the propositions compared.

## What it saw of our work

It was told not to open our files of the chapters that it was writing, nor our lists of statements and the pages on them. It
needed our signs, and so it was given the files that define them, `PM/Kinds.lean` and `PM/Kind*.lean`, and other chapters for
the style. The files on signs state some propositions again, for classes and relations: `qsym33_21` is ✱33·21 in that form. Of
the 468 propositions of ✱30 to ✱37 they have 102 so.

The records of its seven sessions have all that its tools gave it to read, cut where it was cut. They are not public. A
program compared each line there with every line of our files. Of the chapters that it was writing it was shown nothing but
the definitions of ✱38 in PM/Star38.lean.

We count a proposition as **exposed** if, in the lines that are ours, its number stands, written out or in a chain such as
"✱33·2, ·21", or a line of a statement of ours with that number; if the other model's notes say that it saw it; if our list of
slips names it, also for ✱72 and ✱73; if it is of ✱38; or if its statement uses our condition on φ, `PairExt`. The files named
are those of which it was shown five lines or more that stand in no other file.

| Chapters | Files on signs | Other chapters of ours | What of ours it was shown on these chapters | Propositions | Exposed | Not exposed |
|---|---|---|---|---|---|---|
| ✱30 to ✱35 | `KindCalculus`, `KindParts`, `KindProducts`, `KindReferents`, `KindRelations`, `KindUnits`, `Kinds` | ✱60, ✱70, ✱71 | ✱33·21 stated again in the introduction to `KindReferents`, by its notes after it had written its own. ✱33·16 named. docs/NAMING.md says that we depart from the print at ✱34·12 and ✱35·89 | 313 | 18 | 295 |
| ✱36 to ✱43 | `KindCalculus`, `KindImages`, `KindProducts`, `KindReferents`, `KindRelations`, `KindUnits`, `Kinds` | ✱60, ✱71 | our definitions of ✱38 (`opLeft`, `opRight`, `opImg`, and `Double`, the condition on ♀). In `KindProducts` two lines of ✱37·353 stated again, and by its notes formulas like those of ✱40·4 and ✱40·41. 18 others named there and in `KindRelations`. docs/NAMING.md says that we depart from the print at ✱40·18 and ✱43·491 | 320 | 50 | 270 |
| ✱50 to ✱53 | `KindCalculus`, `KindProducts`, `KindRelations`, `KindUnits`, `Kinds` | ✱30, ✱35, ✱37, ✱38, ✱40, ✱41, ✱42, ✱43 | nothing found | 190 | 13 | 177 |
| ✱54 to ✱56 | `KindCalculus`, `KindCouples`, `KindPairClasses`, `KindPairs`, `KindParts`, `KindProducts`, `KindRelations`, `KindUnits`, `Kinds` | ✱35, ✱37, ✱38, ✱40, ✱41, ✱43 | `PairExt`, our condition on φ, from `KindPairs`. Its statements of ✱54·44 to ✱54·452, ✱55·41 and ✱55·42 use it | 158 | 12 | 146 |
| ✱60 to ✱62 | `KindCalculus`, `KindParts`, `KindProducts`, `KindReferents`, `KindRelations`, `KindUnits`, `Kinds` | ✱37, ✱38, ✱40, ✱41, ✱42, ✱43, ✱50, ✱51, ✱52, ✱53, ✱54, ✱55, ✱56 | ✱60·2, ✱60·55, ✱62·34, ✱62·5, ✱62·51, ✱62·53, ✱62·54 and ✱62·57 named, in `KindParts` and `KindReferents`, with a remark on some | 119 | 12 | 107 |
| ✱70, ✱71 | `KindCalculus`, `KindParts`, `KindProducts`, `KindRelations`, `KindSides`, `KindUnits`, `Kinds` | ✱37, ✱38, ✱41, ✱50, ✱51, ✱52, ✱53, ✱55, ✱56, ✱60, ✱61, ✱62 | ✱71·25 named, in our list of corrections to the text | 182 | 8 | 174 |
| ✱72, ✱73 | `KindCalculus`, `KindParts`, `KindProducts`, `KindReferents`, `KindRelations`, `KindUnits`, `Kinds` | ✱30, ✱32, ✱34, ✱37, ✱38, ✱40, ✱41, ✱42, ✱50, ✱51, ✱52, ✱53, ✱54, ✱55, ✱60, ✱61, ✱62, ✱70, ✱71 | nothing found | 188 | 2 | 186 |
| All | | | | 1,470 | 115 | 1,355 |

For ✱30 to ✱43 alone, 68 of 633 are exposed, and 565 are not. What the count does not catch is a line of ours that says the
same as a proposition and does not have its number. And a proposition that is not exposed is still written in our signs, and
with our ways of putting types, scopes and added conditions.

## What was changed in its text

- Brackets were added in nine statements, which Lean could not read without them: ✱53·614, ✱53·615, ✱71·38 and ✱71·381, for
  the sign −, and ✱73·811, ✱73·812, ✱73·82, ✱73·821 and ✱73·83, which have p'κ − … .
- The type of an identity was written out in three: ✱38·3, `b38_3_printed` beside it, and ✱38·31.
- Each statement was a theorem with its proof left open. It is a definition of a proposition here (`def b30_1 : Prop`), since
  the repository allows no open proof. The docstrings are comments, and each file has a header of ours. "Independent
  statements" in the comments of three files is the model's own phrase.

A program that compares all 1,593 statements with what the model wrote finds no other difference. The files as it wrote them
are not public.

In ✱30 to ✱37 its statements are for things of any kind, and `Compare.lean` takes them at terms, where ours are. It asks there
of some letters that a predicative function gives them, and of some functions of a term that they have equivalent values for
identical terms. At terms both are theorems, which `Compare.lean` supplies.

The files have further statements, of printed forms that are wrong and of formulas in PM's text. The additional statements are
retained with the changes listed above, and are not compared. The comparison alters one statement for each of 1,468 numbered
propositions.

## The files

| File | What it holds |
|---|---|
| `Theirs/` | the other model's statements; `b30_1` is ✱30·1 |
| `Compare.lean` | the program that asks whether one statement gives another |
| `ByHand.lean` | the equivalences that are proved by hand, and ✱40·69 |
| `Check.lean` | goes through `data/second_statement.tsv`; alters one statement for each of 1,468 of the propositions, and plants five faults in ours, for the control |

`scripts/second_statement.py --check` compiles these into `.lake/second_statement` and runs them. They are in none of the
libraries that `lake build` builds, and no file under `PM/` imports them.
