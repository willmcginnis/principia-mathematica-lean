$( pm-ramified.mm: a Metamath export of Principia Mathematica *9-*13.101, with propositions of *13, *14 and *20
   (Whitehead and Russell, Vol. I, 1910) with the axiom of reducibility, under *10's alternative method, written by
   scripts/pm_mm/pm_ramified.py 0.5.0. Do not edit: regenerate.

   Built under design choices that are not yet decided: the export is written from the Lean proof terms, but for Part 7;
   types are fixed (one typecode per type used); a real function variable is a term applied to variables
   and putting a variable in is beta, a judgment, never an equality; *4.71 and *5.61, which pm.mm lacks,
   are added here only.

   What it keeps of PM's orders is one distinction. Individuals and predicative functions of individuals
   (p1, p2) are sorts of their own, and a quantifier may range over them. Any other function is schematic: no
   order is stated for it, and no quantifier ranges over it. 'Predicative' is meant as PM p. 172 defines it, a
   function that is a matrix. No rule here tests the order of a formula, since there is no comprehension rule.
   This is a fragment at fixed types, not PM's hierarchy of orders.

   Part 1 is metamath/pm.mm, sha256
   f329faea273e3d8b9ebcdc844f63367cd1b6be7cfd4d4714326897030dd3d913,
   from its first section on, with its wff variables x, y, z, ph renamed x0, y0, z0, ph0 (x, y, z are
   individuals here; checkmm refuses a token declared with two typecodes); its statements and proofs are
   otherwise pm.mm's. Added after it: *4.71 and *5.61, which the proofs of *10.55 and *10.57 cite, and the
   theorems their proofs cite that pm.mm lacks. Part 2: the sorts and formula building. Part 3, from PM's
   text: *10.1, *10.11, *10.12 at individuals and at predicative functions of an individual, *12.1, *12.11,
   and the definitions *10.01-*10.03, *11.01-*11.06, *13.01. Part 4, not from PM: the judgment rules
   (scaffolding). Part 5: nine judgment lemmas derived from Parts 1 and 4. Part 6: the theorems of *9-*13.101
   (the numbered propositions of data/pm_mm_ramified_roots.txt at individuals, and the theorems their Lean
   proofs cite at the types cited), each written from its Lean proof term, one citation per node (a hypothesis
   given for every y and used at another variable is generalized and instantiated), with the judgment steps
   where Lean's kernel identified two formulas derived from Parts 1, 4 and 5; scripts/pm_mm/pm_ramified.py
   lists those not written, with the reason. Part 7: the definitions *14.01, *14.02, *14.03, *20.01 and *20.02, and
   45 propositions of *13, *14 and *20, whose proofs were expanded by a program from outlines written for this file
   (scripts/pm_mm/ramified_star13_20.py); they are not Lean's and do not follow PM's steps.

   What is checked (pm_ramified.py --check): Part 1 is pm.mm renamed, token for token, up to the theorems
   added, each of which is its Lean theorem's statement; each ax- and df-
   statement (Part 1's included; not the five of Part 7, which ramified_sound.py checks) is, token for token, its
   Lean declaration's statement at the types used,
   printed by Lean (scripts/pm_mm/RamifiedBase.lean) with the typecode of each variable and the $d its
   binders give; every $a is syntax, from PM or scaffolding by name; each syntax statement is the one listed
   by hand in data/pm_mm_ramified_syntax.txt, and none builds a term of an individual or predicative sort; no
   scaffolding asserts a formula; the sign = occurs in no $a but wident, its syntax, df-ident (*13.01), and
   df-desc and df-descex (*14.01, *14.02);
   each theorem of Part 6 is its Lean declaration's statement at its types, token for token, with exactly the
   $d Lean's binders give, its proof cites what the Lean proof term cites, and its axiom trace contains *12.1
   or *12.11 exactly when Lean's statement needs reducibility.
   scripts/pm_mm/ramified_sound.py has Lean prove every $a |- statement, the scaffolding included, read as
   docs/PM_RAMIFIED.md says: a judgment as the equality of two formulas of Lean. What is not checked by any
   program: the induction from there to every theorem of the file (docs/PM_RAMIFIED.md). A verifier that accepts
   this file shows that each $p follows from the $a; tests/test_pm_ramified.py runs the three verifiers CI
   pins on it and on planted copies.

   Labels: ax- PM's primitive propositions and rule, df- PM's definitions, w and t formula and term
   building (wdf the syntax of judgments), cv- scaffolding ($a) and the derived cv-imp, cv-and, cv-iff
   ($p), bt- derived beta lemmas; in Part 6 a theorem's label is its Lean name without PM., then its types
   if they are not all individuals (q10_1-p1: PM.q10_1 at predicative functions of an individual). $)
$( ==== Part 1. metamath/pm.mm, its wff variables x y z ph renamed x0 y0 z0 ph0. $)
$( ---- Not from PM's text: constants, variables, formula building, the syntax of judgments. $)
$c ( ) -. \/ -> /\ <-> [ ] =Df wff |- $.
$v p q r s a b c h ph0 x0 y0 z0 $.
w.p $f wff p $.
w.q $f wff q $.
w.r $f wff r $.
w.s $f wff s $.
w.a $f wff a $.
w.b $f wff b $.
w.c $f wff c $.
w.h $f wff h $.
w.ph $f wff ph0 $.
w.x $f wff x0 $.
w.y $f wff y0 $.
w.z $f wff z0 $.
$( syntax: -. p is a wff. PM's counterpart is *1.7 (if p is an elementary proposition, ~p is one), a primitive proposition about which signs are propositions; Metamath states formation as syntax axioms, which a proof cites where it builds a formula with that sign (one that substitutes only variables, as t2_07's does, cites none). PM *1.7, Vol. I (1910) p. 101: *1.7 . If \(p\) is an elementary proposition, \(\sim{p}\) is an elementary proposition. Pp. $)
wn $a wff -. p $.
$( syntax: ( p \/ q ) is a wff. PM's counterpart is *1.71 (if p and q are elementary propositions, p v q is one); stated as a syntax axiom, as for wn. PM *1.71, Vol. I (1910) p. 101: *1.71 . If \(p\) and \(q\) are elementary propositions, \(p \lor q\) is an elementary proposition. Pp. $)
wo $a wff ( p \/ q ) $.
$( syntax for the defined sign of *1.01, so that statements can be written as PM writes them; it asserts nothing (a wff-builder), and df-imp says what it abbreviates. $)
wi $a wff ( p -> q ) $.
$( syntax for the defined sign of *3.01 (PM's dot), as for wi; df-and says what it abbreviates. $)
wa $a wff ( p /\ q ) $.
$( syntax for the defined sign of *4.01, as for wi; df-iff says what it abbreviates. $)
wb $a wff ( p <-> q ) $.
$( syntax of the judgment [ A =Df B ], 'A and B are the same formula once the definitions are unfolded'. Metamath has no definitions and no definitional equality; PM's definitions are rules about the symbolism ('Df', p. 98). The judgment is the place where they are used. PM on 'Df', Vol. I (1910) p. 98: Here the letters "Df" stand for "definition." They and the sign of equality together are to be regarded as forming one symbol, standing for "is defined to mean." Whatever comes to the left of the sign of equality is defined to mean the same as what comes to the right of it. Definition is not among the primitive ideas, because definitions are concerned solely with the symbolism, not with what is symbolised; they are introduced for practical convenience, and are theoretically unnecessary. $)
wdf $a wff [ p =Df q ] $.

$( ---- From PM's text: the primitive propositions and the rule of inference (*1). $)
$( ax-mp: PM *1.1, Vol. I (1910) p. 98. Transcription: *1.1 . Anything implied by a true elementary proposition is true. Pp PM *1.11, p. 99: *1.11 . When \(\phi x\) can be asserted, where \(x\) is a real variable, and \(\phi x \supset \psi x\) can be asserted, where \(x\) is a real variable, then \(\psi x\) can be asserted, where \(x\) is a real variable. Pp. Note: PM states *1.1 in words. pm.mm renders it, as PM/Basic.lean's Thm.mp does, as: from |- p and |- ( p -> q ), |- q. *1.11 (p. 99) is the same rule for assertions containing real variables; in pm.mm every statement is a schema, so ax-mp serves for both. Lean: PM.Thm.mp. $)
${
  ax-mp.1 $e |- p $.
  ax-mp.2 $e |- ( p -> q ) $.
  ax-mp $a |- q $.
$}
$( ax-taut: PM *1.2 (Taut), Vol. I (1910) p. 100. Transcription: \vdash \colon p \lor p.\supset.p \quad \text{Pp}. In PM's list of propositions referred to by names: Taut, \(\vdash : p \lor p. \supset . p\). Lean: PM.Thm.taut. $)
ax-taut $a |- ( ( p \/ p ) -> p ) $.
$( ax-add: PM *1.3 (Add), Vol. I (1910) p. 100. Transcription: \vdash \colon q.\supset .p \lor q \qquad \text{Pp}. In PM's list of propositions referred to by names: Add, \(\vdash : q. \supset .p \lor q\). Lean: PM.Thm.add. $)
ax-add $a |- ( q -> ( p \/ q ) ) $.
$( ax-perm: PM *1.4 (Perm), Vol. I (1910) p. 100. Transcription: \vdash \colon p \lor q.\supset.p \lor p \qquad \text{Pp}. In PM's list of propositions referred to by names: Perm, \(\vdash : p \lor q. \supset . q \lor p\). Note: data/vol1.jsonl (Gutenberg #78050) reads 'p v q . -> . p v p' at *1.4; the 1910 print has 'q v p' (docs/FIDELITY.md, 'What the proofs found in the text': entry 1 of the text audit's Vol I list, confirmed by its human check), and the same transcription's list of propositions referred to by names (data/naming/pm_names.json) prints Perm with q v p. The transcribed variant is not a theorem (PM/Star2.lean, star1_4_variant_not_a_theorem). pm.mm, like PM/Basic.lean, has q v p. Lean: PM.Thm.perm. $)
ax-perm $a |- ( ( p \/ q ) -> ( q \/ p ) ) $.
$( ax-assoc: PM *1.5 (Assoc), Vol. I (1910) p. 101. Transcription: \vdash \colon p \lor (q \lor r).\supset.q \lor (p\lor r) \qquad \text{Pp} In PM's list of propositions referred to by names: Assoc, \(\vdash : p \lor (q \lor r). \supset .q \lor (p \lor r)\). Lean: PM.Thm.assoc. $)
ax-assoc $a |- ( ( p \/ ( q \/ r ) ) -> ( q \/ ( p \/ r ) ) ) $.
$( ax-sum: PM *1.6 (Sum), Vol. I (1910) p. 101. Transcription: \vdash \colon\ldotp q\supset r.\supset\colon p \lor q.\supset.p \lor r \qquad \text{Pp} In PM's list of propositions referred to by names: Sum, \(\vdash\colon\ldotp q \supset r. \supset \colon p \lor q. \supset . p \lor r\). Lean: PM.Thm.sum. $)
ax-sum $a |- ( ( q -> r ) -> ( ( p \/ q ) -> ( p \/ r ) ) ) $.

$( ---- From PM's text: the definitions (*1.01, *3.01, *4.01), as judgments [ A =Df B ]. $)
$( df-imp: PM *1.01, Vol. I (1910) p. 98. Transcription: p\supset q.=.\sim {p} \lor q \qquad \text{Df}. Lean: PM.F.imp. $)
df-imp $a |- [ ( p -> q ) =Df ( -. p \/ q ) ] $.
$( df-and: PM *3.01, Vol. I (1910) p. 116. Transcription: p . q . = {\sim} ({\sim} p \lor {\sim} q) \quad \text{Df} Lean: PM.F.and. $)
df-and $a |- [ ( p /\ q ) =Df -. ( -. p \/ -. q ) ] $.
$( df-iff: PM *4.01, Vol. I (1910) p. 122. Transcription: p\equiv q.=.p\supset q.q\supset p\quad \text{Df} Lean: PM.F.iff. $)
df-iff $a |- [ ( p <-> q ) =Df ( ( p -> q ) /\ ( q -> p ) ) ] $.

$( ---- Not from PM's text: Metamath scaffolding (the use of definitions). $)
$( cv-refl (scaffolding, not from PM): [ A =Df A ]: every formula is its own unfolding. $)
cv-refl $a |- [ p =Df p ] $.
$( cv-sym (scaffolding, not from PM): a definition may be read in either direction. $)
${
  cv-sym.1 $e |- [ p =Df q ] $.
  cv-sym $a |- [ q =Df p ] $.
$}
$( cv-trans (scaffolding, not from PM): two replacements in a row are one. $)
${
  cv-trans.1 $e |- [ p =Df q ] $.
  cv-trans.2 $e |- [ q =Df r ] $.
  cv-trans $a |- [ p =Df r ] $.
$}
$( cv-neg (scaffolding, not from PM): a replacement inside ~. $)
${
  cv-neg.1 $e |- [ p =Df q ] $.
  cv-neg $a |- [ -. p =Df -. q ] $.
$}
$( cv-or (scaffolding, not from PM): a replacement inside v (both sides at once). $)
${
  cv-or.1 $e |- [ p =Df q ] $.
  cv-or.2 $e |- [ r =Df s ] $.
  cv-or $a |- [ ( p \/ r ) =Df ( q \/ s ) ] $.
$}
$( cv-mp (scaffolding, not from PM): a formula may be replaced by one with the same unfolding: what PM does silently whenever it uses a definition, and what Lean's kernel does by unfolding F.imp, F.and, F.iff. Without it no definition could be used. $)
${
  cv-mp.1 $e |- p $.
  cv-mp.2 $e |- [ p =Df q ] $.
  cv-mp $a |- q $.
$}

$( ---- The theorems, in an order where each follows those its proof cites. $)

  $( t2_01: PM *2.01, Vol. I (1910) p. 104. Lean PM.t2_01, PM/Replay.lean line 14. $)
  t2_01 $p |- ( ( p -> -. p ) -> -. p ) $=
    ( wn wo wi ax-taut df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ABZMCZMDZAMDZMDZMEONBZMCZQNMFSPBZMCZQRTMMNPNNPNGPNAMFHIJMGKQUAPMFHIIL $.

  $( t2_02: PM *2.02, Vol. I (1910) p. 104. Lean PM.t2_02, PM/Replay.lean line 18. $)
  t2_02 $p |- ( q -> ( p -> q ) ) $=
    ( wn wo wi ax-add df-imp cv-refl cv-sym cv-trans cv-or cv-mp )
    BACZBDZEZBABEZEZMBFOBCZNDZQBNGSRPDZQRRNPRHNNPNHPNABGIJKQTBPGIJJL $.

  $( t2_03: PM *2.03, Vol. I (1910) p. 104. Lean PM.t2_03, PM/Replay.lean line 22. $)
  t2_03 $p |- ( ( p -> -. q ) -> ( q -> -. p ) ) $=
    ( wn wo wi ax-perm df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZBCZDZONDZEZAOEZBNEZEZNOFRPCZQDZUAPQGUCSCZTDZUAUBUDQTPSPPSPHSPAOGIJKQQTQHTQBNGIJLUAUESTGIJJM $.

  $( t2_04: PM *2.04, Vol. I (1910) p. 104. Lean PM.t2_04, PM/Replay.lean line 26. $)
  t2_04 $p |- ( ( p -> ( q -> r ) ) -> ( q -> ( p -> r ) ) ) $=
    ( wn wo wi ax-assoc df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp )
    ADZBDZCEZEZPOCEZEZFZABCFZFZBACFZFZFZOPCGUARDZTEZUFRTHUHUCDZUEEZUFUGUITUERUCROUBEZUCOOQUBOIQQUBQI
    UBQBCHJKLUCUKAUBHJKMTPUDEZUEPPSUDPISSUDSIUDSACHJKLUEULBUDHJKLUFUJUCUEHJKKN $.

  $( t2_05: PM *2.05, Vol. I (1910) p. 104. Lean PM.t2_05, PM/Replay.lean line 30. $)
  t2_05 $p |- ( ( q -> r ) -> ( ( p -> q ) -> ( p -> r ) ) ) $=
    ( wi wn wo ax-sum df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    BCDZAEZBFZPCFZDZDZOABDZACDZDZDZPBCGTOEZSFZUDOSHUFUEUCFZUDUEUESUCUEISQEZRFZUCQRHUIUAEZUBFZUCUHUJR
    UBQUAQQUAQIUAQABHJKLRRUBRIUBRACHJKMUCUKUAUBHJKKMUDUGOUCHJKKN $.

  $( t2_06: PM *2.06, Vol. I (1910) p. 104. Lean PM.t2_06, PM/Replay.lean line 34. $)
  t2_06 $p |- ( ( p -> q ) -> ( ( q -> r ) -> ( p -> r ) ) ) $=
    ( wi t2_05 wn wo t2_04 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    BCDZABDZACDZDZDZRQSDZDZABCEBFCGZAFZBGZUECGZDZDZUFUDUGDZDZDZUAUCDZUDUFUGHULUIFZUKGZUMUIUKIUOUAFZU
    CGZUMUNUPUKUCUIUAUIUDFZUHGZUAUDUHIUSQFZTGZUAURUTUHTUDQUDUDQUDJQUDBCIKLMZUHUFFZUGGZTUFUGIVDRFZSGZ
    TVCVEUGSUFRUFUFRUFJRUFABIKLMZUGUGSUGJSUGACIKLZNTVFRSIKLLNUAVAQTIKLLMUKVCUJGZUCUFUJIVIVEUBGZUCVCV
    EUJUBVGUJURUGGZUBUDUGIVKUTSGZUBURUTUGSVBVHNUBVLQSIKLLNUCVJRUBIKLLNUMUQUAUCIKLLOP $.

  $( t2_07: PM *2.07, Vol. I (1910) p. 105. Lean PM.t2_07, PM/Replay.lean line 38. $)
  t2_07 $p |- ( p -> ( p \/ p ) ) $=
    ( ax-add )
    AAB $.

  $( t2_08: PM *2.08, Vol. I (1910) p. 105. Lean PM.t2_08, PM/Replay.lean line 43. $)
  t2_08 $p |- ( p -> p ) $=
    ( wo wi t2_07 ax-taut t2_05 ax-mp )
    AAABZCZAACZADHACIJCAEAHAFGG $.

  $( t2_1: PM *2.1, Vol. I (1910) p. 105. Lean PM.t2_1, PM/Replay.lean line 56. $)
  t2_1 $p |- ( -. p \/ p ) $=
    ( wi wn wo t2_08 df-imp cv-refl cv-trans cv-mp )
    AABZACADZAEJKKAAFKGHI $.

  $( t2_11: PM *2.11, Vol. I (1910) p. 105. Lean PM.t2_11, PM/Replay.lean line 60. $)
  t2_11 $p |- ( p \/ -. p ) $=
    ( wn wo t2_1 ax-perm ax-mp wi cv-refl df-imp cv-sym cv-trans cv-mp )
    AABZCZNNNMACNADMAEFNBNCZNNGZNDOOPOHPONNIJKLZFQF $.

  $( t2_12: PM *2.12, Vol. I (1910) p. 105. Lean PM.t2_12, PM/Replay.lean line 64. $)
  t2_12 $p |- ( p -> -. -. p ) $=
    ( wn wo wi t2_11 cv-refl df-imp cv-sym cv-trans cv-mp )
    ABZKBZCZALDZKEMMNMFNMALGHIJ $.

  $( t2_13: PM *2.13, Vol. I (1910) p. 106. Lean PM.t2_13, PM/Replay.lean line 68. $)
  t2_13 $p |- ( p \/ -. -. -. p ) $=
    ( wn wo t2_11 wi t2_12 ax-sum ax-mp )
    AABZCZAIBBZCZADIKEJLEIFAIKGHH $.

  $( t2_14: PM *2.14, Vol. I (1910) p. 106. Lean PM.t2_14, PM/Replay.lean line 72. $)
  t2_14 $p |- ( -. -. p -> p ) $=
    ( wn wo wi t2_13 ax-perm df-imp cv-refl cv-sym cv-trans cv-or cv-mp ax-mp )
    AABBZBZCZNADZAEPOACZDZPQDZAOFSPBZRCZTPRGUBUAQCZTUAUARQUAHRRQRHQRNAGIJKTUCPQGIJJLM $.

  $( t2_15: PM *2.15, Vol. I (1910) p. 106. Lean PM.t2_15, PM/Replay.lean line 76. $)
  t2_15 $p |- ( ( -. p -> q ) -> ( -. q -> p ) ) $=
    ( wn wo wi t2_12 t2_05 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_14 t2_03 )
    ACZCZBDZCZBCZCZSDZDZRBEZUBAEZEZUECZCZUEUJCCZUJUEUKUBUCDZUEULCZCZULUNCCZUNBUCEZUOBFULUNEZUPUOEZUL
    FUNUOEZUQUREZUNFUSUQULUOEZEZEZUSUTEZULUNUOGVCUSCZVBDZVDUSVBHVFVEUTDZVDVEVEVBUTVEIVBUQCZVADZUTUQV
    AHVIVHURDZUTVHVHVAURVHIVAUMUODZURULUOHVKUPCZUODZURUMVLUOUOULUPULULUPULIUPULBUCHJKLZUOIMURVMUPUOH
    JKKMUTVJUQURHJKKMVDVGUSUTHJKKNOOOUNPOULPOUMUASUCDZDZDZULUEEZVQCZCZVQVTCCZVTUPUFRUCEZEZEZWARBUCGV
    QVTEZWDWAEZVQFVTWAEZWEWFEZVTFWGWEVQWAEZEZEZWGWHEZVQVTWAGWKWGCZWJDZWLWGWJHWNWMWHDZWLWMWMWJWHWMIWJ
    WECZWIDZWHWEWIHWQWPWFDZWHWPWPWIWFWPIWIVSWADZWFVQWAHWSWDCZWADZWFVSWTWAWAVQWDVQVLWCDZWDUMVLVPWCVNV
    PUFCZWBDZWCUAXCVOWBTUFTTUFTIUFTRBHJKLZVOVOWBVOIWBVORUCHJKZMWCXDUFWBHJKMWDXBUPWCHJKLWAIMWFXAWDWAH
    JKKMWHWRWEWFHJKKMWLWOWGWHHJKKNOOOVTPOVQPOVPCZUEDZVQVREZXHCZCZXHXKCCZXKTVOEZTUDEZEZXLVOCZUDDZXOXQ
    CZCZXQXSCCZXSWBUBSEZEZXTRUBQXQXSEZYBXTEZXQFXSXTEZYCYDEZXSFYEYCXQXTEZEZEZYEYFEZXQXSXTGYIYECZYHDZY
    JYEYHHYLYKYFDZYJYKYKYHYFYKIYHYCCZYGDZYFYCYGHYOYNYDDZYFYNYNYGYDYNIYGXRXTDZYDXQXTHYQYBCZXTDZYDXRYR
    XTXTXQYBXQWBCZYADZYBXPYTUDYAVOWBXFLUDUDYAUDIYAUDUBSHJKZMYBUUAWBYAHJKLXTIMYDYSYBXTHJKKMYFYPYCYDHJ
    KKMYJYMYEYFHJKKNOOOXSPOXQPOVOUDEZXOEZXQXOEZTVOUDGUUDUUCCZXODZUUEUUCXOHUUGXRXODZUUEUUFXRXOXOUUCXQ
    UUCXQXQVOUDHXQIKLXOIMUUEUUHXQXOHJKKNOXHXKEZXOXLEZXHFXKXLEZUUIUUJEZXKFUUKUUIXHXLEZEZEZUUKUULEZXHX
    KXLGUUOUUKCZUUNDZUUPUUKUUNHUURUUQUULDZUUPUUQUUQUUNUULUUQIUUNUUICZUUMDZUULUUIUUMHUVAUUTUUJDZUULUU
    TUUTUUMUUJUUTIUUMXJXLDZUUJXHXLHUVCXOCZXLDZUUJXJUVDXLXLXHXOXHXMCZXNDZXOXGUVFUEXNVPXMVPVPXMVPIXMVP
    TVOHJKLUEUEXNUEIXNUETUDHJKZMXOUVGXMXNHJKLXLIMUUJUVEXOXLHJKKMUULUVBUUIUUJHJKKMUUPUUSUUKUULHJKKNOO
    OXKPOXHPOVPUEEZULVPEZVREZEZXHXIEZULVPUEGUVLUVICZUVKDZUVMUVIUVKHUVOXJXIDZUVMUVNXJUVKXIUVIXHUVIXHX
    HVPUEHXHIKLUVKUVJCZVRDZXIUVJVRHUVRVSVRDZXIUVQVSVRVRUVJVQUVJVQVQULVPHVQIKLVRIMXIUVSVQVRHJKKMUVMUV
    PXHXIHJKKNOOOUEUJEZUEUKEZUEFUJUKEUVTUWAEUJFUEUJUKGOOOUJPOUEPOUDCZUCADZDZUEUHEZUWDCZCZUWDUWGCCZUW
    GUWGUWHSAEZUWGAPSCADZCZUWDDZUWIUWGEZUWLCZCZUWLUWOCCZUWOUWIYAUGEZEZUWPUBSAGUWLUWOEZUWRUWPEZUWLFUW
    OUWPEZUWSUWTEZUWOFUXAUWSUWLUWPEZEZEZUXAUXBEZUWLUWOUWPGUXEUXACZUXDDZUXFUXAUXDHUXHUXGUXBDZUXFUXGUX
    GUXDUXBUXGIUXDUWSCZUXCDZUXBUWSUXCHUXKUXJUWTDZUXBUXJUXJUXCUWTUXJIUXCUWNUWPDZUWTUWLUWPHUXMUWRCZUWP
    DZUWTUWNUXNUWPUWPUWLUWRUWLUWICZUWQDZUWRUWKUXPUWDUWQUWJUWIUWJUWJUWIUWJIUWIUWJSAHJKLZUWDYACZUGDZUW
    QUWBUXSUWCUGUDYAUUBLUWCUWCUGUWCIUGUWCUBAHJKZMUWQUXTYAUGHJKMUWRUXQUWIUWQHJKLUWPIMUWTUXOUWRUWPHJKK
    MUXBUXLUWSUWTHJKKMUXFUXIUXAUXBHJKKNOOOUWOPOUWLPOUWDUWGEZUWLUWMEZUWDFUYBUWJUWDEZUWJUWGEZEZEZUYBUY
    CEZUWJUWDUWGGUYGUYBCZUYFDZUYHUYBUYFHUYJUYIUYCDZUYHUYIUYIUYFUYCUYIIUYFUYDCZUYEDZUYCUYDUYEHUYMUWNU
    WMDZUYCUYLUWNUYEUWMUYDUWLUYDUWLUWLUWJUWDHUWLIKLUYEUWKUWGDZUWMUWJUWGHUYOUXPUWGDZUWMUWKUXPUWGUWGUX
    RUWGIMUWMUYPUWIUWGHJKKMUYCUYNUWLUWMHJKKMUYHUYKUYBUYCHJKKNOOOUWGUWHCCZEZUWGUWHEZUYSUYRUWGFUWHUYQE
    UYSUYREUWHFUWGUWHUYQGOOUYQUWHEUYRUYSEUWHPUWGUYQUWHGOOOUWGPOUWDPOUWFUIUAUWCDZDZDZCZCZUWDUWEEZVUDC
    ZCZVUDUDUWCEZXNTUWCEZEZEZVUGTUDUWCGVUBVUDEZVUKVUGEZVUBFVUDVUGEZVULVUMEZVUDFVUNVULVUBVUGEZEZEZVUN
    VUOEZVUBVUDVUGGVURVUNCZVUQDZVUSVUNVUQHVVAVUTVUODZVUSVUTVUTVUQVUOVUTIVUQVULCZVUPDZVUOVULVUPHVVDVV
    CVUMDZVUOVVCVVCVUPVUMVVCIVUPVUCVUGDZVUMVUBVUGHVVFVUKCZVUGDZVUMVUCVVGVUGVUGVUBVUKVUBVUHCZVUJDZVUK
    UWFVVIVUAVUJUWDVUHUWDUWDVUHUWDIVUHUWDUDUWCHJKLVUAXNCZVUIDZVUJUIVVKUYTVUIUEXNUVHLUYTUYTVUIUYTIVUI
    UYTTUWCHJKMVUJVVLXNVUIHJKMVUKVVJVUHVUJHJKLVUGIMVUMVVHVUKVUGHJKKMVUOVVEVULVUMHJKKMVUSVVBVUNVUOHJK
    KNOOOVUDPOVUDVUBEZVUDVUEEZVUBPVVMVUFVUBDZVVNVUDVUBHVVOVUFVUEDZVVNVUFVUFVUBVUEVUFIVUBUWFUWEDZVUEU
    WFUWFVUAUWEUWFIVUAUIUHDZUWEUIUIUYTUHUIIUYTXCUGDZUHUAXCUWCUGXEUYAMUHVVSUFUGHJKMUWEVVRUEUHHJKMVUEV
    VQUWDUWEHJKMVVNVVPVUDVUEHJKKNOOO $.

  $( t2_16: PM *2.16, Vol. I (1910) p. 107. Lean PM.t2_16, PM/Replay.lean line 80. $)
  t2_16 $p |- ( ( p -> q ) -> ( -. q -> -. p ) ) $=
    ( wn wi t2_03 t2_12 ax-mp t2_05 wo t2_06 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ABCZCZDZRACZDZDZABDZUBDZAREUDTDZUCUEDZBSDZUFRRDZUHUHUIBFBREGRBEGABSHGUABIZUASIZDZUKSUAIZDZUJUMDZ
    DZDZUFUGDZUJUKUMJUQULCZUPIZURULUPKUTUFCZUGIZURUSVAUPUGULUFULUJCZUKIZUFUJUKKVDUDCZTIZUFVCVEUKTUJU
    DUJUJUDUJLUDUJABKMNOZUKUKTUKLTUKASKMNZPUFVFUDTKMNNOUPUNCZUOIZUGUNUOKVJUCCZUEIZUGVIVKUOUEUNUCUNUK
    CZUMIZUCUKUMKVNTCZUBIZUCVMVOUMUBUKTVHOUMUMUBUMLUBUMRUAKMNZPUCVPTUBKMNNOUOVCUMIZUEUJUMKVRVEUBIZUE
    VCVEUMUBVGVQPUEVSUDUBKMNNPUGVLUCUEKMNNPURVBUFUGKMNNQGG $.

  $( t2_17: PM *2.17, Vol. I (1910) p. 108. Lean PM.t2_17, PM/Replay.lean line 84. $)
  t2_17 $p |- ( ( -. q -> -. p ) -> ( p -> q ) ) $=
    ( wn wo wi t2_14 t2_05 ax-mp t2_03 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp t2_06 )
    BCZCZACZDZCZTBDZDZCZCZRTEZABEZEZUFCZCZUFUAUCEZUKTSDZCZUCDZULUOCZCZUOUQCZCZUQASEZUHEZUSSBEVABFASB
    GHURUPEZVAUSEZUPFVBUOUSEZEZVBVCEZURUOIVEVBCZVDDZVFVBVDJVHVGVCDZVFVGVGVDVCVGKVDUPUSDZVCUOUSJVJVAC
    ZUSDZVCUPVKUSUSUOVAUOUTCZUHDZVAUNVMUCUHUMUTUMUMUTUMKUTUMASJLMZNUCUCUHUCKUHUCABJLMZOVAVNUTUHJLMNU
    SKOVCVLVAUSJLMMOVFVIVBVCJLMMPHHUQFHUOFHUBUMDZUOULEZVQCZCZVQVTCZCZVTUGUTEZWBRAIWAVSEZWCWBEZVSFWDV
    QWBEZEZWDWEEZWAVQIWGWDCZWFDZWHWDWFJWJWIWEDZWHWIWIWFWEWIKWFVSWBDZWEVQWBJWLWCCZWBDZWEVSWMWBWBVQWCV
    QUGCZUTDZWCUBWOUMUTUAUGUAUAUGUAKUGUARTJLMNZVOOWCWPUGUTJLMNWBKOWEWNWCWBJLMMOWHWKWDWEJLMMPHHVTFHVQ
    FHUAUMEZUMUCEZULEZEZVQVREZUAUMUCQXAWRCZWTDZXBWRWTJXDVSVRDZXBXCVSWTVRWRVQWRVQVQUAUMJVQKMNWTWSCZUL
    DZVRWSULJXGUPULDZVRXFUPULULWSUOWSUOUOUMUCJUOKMNULKOVRXHUOULJLMMOXBXEVQVRJLMMPHHUJUEEZULUKEZUEFXI
    UDUKEZEZXIXJEZUJUDIXLXICZXKDZXMXIXKJXOXNXJDZXMXNXNXKXJXNKXKUEUKDZXJUDUKJXQULCZUKDZXJUEXRUKUKUDUL
    UDUDULUDKULUDUAUCJLMNUKKOXJXSULUKJLMMOXMXPXIXJJLMMPHHUFFHUFUDEZUFUIEZUDFXTUJUDDZYAUFUDJYBUJUIDZY
    AUJUJUDUIUJKUDWOUHDZUIUBWOUCUHWQVPOUIYDUGUHJLMOYAYCUFUIJLMMPH $.

  $( t2_18: PM *2.18, Vol. I (1910) p. 108. Lean PM.t2_18, PM/Replay.lean line 88. $)
  t2_18 $p |- ( ( -. p -> p ) -> p ) $=
    ( wn wo wi t2_12 t2_05 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_14 t2_01 )
    ABZBZACZBZACZBZBZQADZADZUCBZBZUCSADZUGTRCZUHUIBZBZUIUKBBZUKSRDZULTRRCZCZUMUOBZBZUOUQBBZUQUDQRDZD
    ZURQRCZUTVABZBZVAVCBBZVCARDZVDAEVAVCDZVEVDDZVAEVCVDDZVFVGDZVCEVHVFVAVDDZDZDZVHVIDZVAVCVDFVLVHBZV
    KCZVMVHVKGVOVNVICZVMVNVNVKVIVNHVKVFBZVJCZVIVFVJGVRVQVGCZVIVQVQVJVGVQHVJVBVDCZVGVAVDGVTVEBZVDCZVG
    VBWAVDVDVAVEVAVAVEVAHZVEVAARGZIJKVDHLVGWBVEVDGIJJLVIVSVFVGGIJJLVMVPVHVIGIJJMNNNVCONVAONVEUTDZVAU
    TDZQARFWEWAUTCZWFVEUTGWGVBUTCZWFWAVBUTUTVEVAVEVAVAWDWCJKUTHLWFWHVAUTGIJJMNUOUQDZUTURDZUOEUQURDZW
    IWJDZUQEWKWIUOURDZDZDZWKWLDZUOUQURFWOWKBZWNCZWPWKWNGWRWQWLCZWPWQWQWNWLWQHWNWIBZWMCZWLWIWMGXAWTWJ
    CZWLWTWTWMWJWTHWMUPURCZWJUOURGXCUTBZURCZWJUPXDURURUOUTUOUDBZUSCZUTTXFUNUSSUDSSUDSHUDSQAGIJKZUNUN
    USUNHUSUNQRGIJZLUTXGUDUSGIJKURHLWJXEUTURGIJJLWLXBWIWJGIJJLWPWSWKWLGIJJMNNNUQONUOONUNBZRCZUOUMDZX
    KBZBZXKXNBBZXNUSRDZXOQPXKXNDZXPXODZXKEXNXODZXQXRDZXNEXSXQXKXODZDZDZXSXTDZXKXNXOFYCXSBZYBCZYDXSYB
    GYFYEXTCZYDYEYEYBXTYEHYBXQBZYACZXTXQYAGYIYHXRCZXTYHYHYAXRYHHYAXMXOCZXRXKXOGYKXPBZXOCZXRXMYLXOXOX
    KXPXKUSBZRCZXPXJYNRRUNUSXIKRHLXPYOUSRGIJKXOHLXRYMXPXOGIJJLXTYJXQXRGIJJLYDYGXSXTGIJJMNNNXNONXKONU
    NRDZSUNDZUMDZDZXKXLDZSUNRFYSYPBZYRCZYTYPYRGUUBXMXLCZYTUUAXMYRXLYPXKYPXKXKUNRGXKHJKYRYQBZUMCZXLYQ
    UMGUUEUPUMCZXLUUDUPUMUMYQUOYQUOUOSUNGUOHJKUMHLXLUUFUOUMGIJJLYTUUCXKXLGIJJMNNUIUKDZUMULDZUIEUKULD
    ZUUGUUHDZUKEUUIUUGUIULDZDZDZUUIUUJDZUIUKULFUUMUUIBZUULCZUUNUUIUULGUUPUUOUUJCZUUNUUOUUOUULUUJUUOH
    UULUUGBZUUKCZUUJUUGUUKGUUSUURUUHCZUUJUURUURUUKUUHUURHUUKUJULCZUUHUIULGUVAUMBZULCZUUHUJUVBULULUIU
    MUIUIUMUIHZUMUISRGZIJKULHLUUHUVCUMULGIJJLUUJUUTUUGUUHGIJJLUUNUUQUUIUUJGIJJMNNNUKONUIONRADZUIUHDZ
    AOUVFUMUHDZDZUVFUVGDZSRAFUVIUVFBZUVHCZUVJUVFUVHGUVLUVKUVGCZUVJUVKUVKUVHUVGUVKHUVHUVBUHCZUVGUMUHG
    UVNUJUHCZUVGUVBUJUHUHUMUIUMUIUIUVEUVDJKUHHLUVGUVOUIUHGIJJLUVJUVMUVFUVGGIJJMNNUAUCDZUHUGDZUAEUCUG
    DZUVPUVQDZUCEUVRUVPUAUGDZDZDZUVRUVSDZUAUCUGFUWBUVRBZUWACZUWCUVRUWAGUWEUWDUVSCZUWCUWDUWDUWAUVSUWD
    HUWAUVPBZUVTCZUVSUVPUVTGUWHUWGUVQCZUVSUWGUWGUVTUVQUWGHUVTUBUGCZUVQUAUGGUWJUHBZUGCZUVQUBUWKUGUGUA
    UHUAUAUHUAHUHUASAGIJKUGHLUVQUWLUHUGGIJJLUVSUWIUVPUVQGIJJLUWCUWFUVRUVSGIJJMNNNUCONUCUADZUCUEDZUAO
    UWMUFUACZUWNUCUAGUWOUFUECZUWNUFUFUAUEUFHUAXFACZUETXFAAXHAHLUEUWQUDAGIJLUWNUWPUCUEGIJJMN $.

  $( t2_2: PM *2.2, Vol. I (1910) p. 108. Lean PM.t2_2, PM/Replay.lean line 92. $)
  t2_2 $p |- ( p -> ( p \/ q ) ) $=
    ( wo wn wi ax-perm ax-add df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_06 )
    ABCZADZCZAQEZTSBACZQEZTBAFRUACZUBTEZUARCZUCAUAEZUEBAGUCUEEZUFUEEZRUAFUGUCDZUECZUHUCUEHUJUFDZUECZ
    UHUIUKUEUEUCUFUCUCUFUCIZUFUCAUAHZJKLUEIMUHULUFUEHJKKNOUARFOUFUDEZUCUDEZAUAQPUOUKUDCZUPUFUDHUQUIU
    DCZUPUKUIUDUDUFUCUFUCUCUNUMKLUDIMUPURUCUDHJKKNOORQCZSEZTSEZRQFUTUSDZSCZVAUSSHVCTDZSCZVAVBVDSSUST
    USUSTUSITUSAQHJKZLSIMVAVETSHJKKNOSUSEZSTEZQRFVGSDZUSCZVHSUSHVJVITCZVHVIVIUSTVIIVFMVHVKSTHJKKNO $.

  $( t2_21: PM *2.21, Vol. I (1910) p. 108. Lean PM.t2_21, PM/Replay.lean line 96. $)
  t2_21 $p |- ( -. p -> ( p -> q ) ) $=
    ( wn wo wi t2_2 df-imp cv-refl cv-sym cv-trans cv-or cv-mp )
    ACZMBDZEZMABEZEZMBFOMCZNDZQMNGSRPDZQRRNPRHNNPNHPNABGIJKQTMPGIJJL $.

  $( t2_24: PM *2.24, Vol. I (1910) p. 108. Lean PM.t2_24, PM/Replay.lean line 100. $)
  t2_24 $p |- ( p -> ( -. p -> q ) ) $=
    ( wn wi t2_21 t2_04 ax-mp )
    ACZABDDZAHBDDZJIIJABEHABFZGAHBFGKG $.

  $( t2_25: PM *2.25, Vol. I (1910) p. 109. Lean PM.t2_25, PM/Replay.lean line 104. $)
  t2_25 $p |- ( p \/ ( ( p \/ q ) -> q ) ) $=
    ( wo wn wi t2_1 ax-assoc ax-mp df-imp cv-refl cv-sym cv-trans cv-or cv-mp )
    ABCZDZOCZAOBEZCZAPBCZCZQQUAOFPABGZHAPBGHQUAEZQSEZUBUCQDZUACZUDQUAIUFUESCZUDUEUEUASUEJAATRAJTTRTJ
    RTOBIKLMMUDUGQSIKLLNH $.

  $( t2_26: PM *2.26, Vol. I (1910) p. 109. Lean PM.t2_26, PM/Replay.lean line 108. $)
  t2_26 $p |- ( -. p \/ ( ( p -> q ) -> q ) ) $=
    ( wn wo wi t2_25 cv-refl df-imp cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZNBDZBEZDNABEZBEZDNBFNNPRNGPOCZBDZROBHTQCZBDZRSUABBOQOOQOGQOABHIJKBGLRUBQBHIJJLM $.

  $( t2_27: PM *2.27, Vol. I (1910) p. 109. Lean PM.t2_27, PM/Replay.lean line 112. $)
  t2_27 $p |- ( p -> ( ( p -> q ) -> q ) ) $=
    ( wn wi wo t2_26 cv-refl df-imp cv-sym cv-trans cv-mp )
    ACABDBDZEZALDZABFMMNMGNMALHIJK $.

  $( t2_3: PM *2.3, Vol. I (1910) p. 109. Lean PM.t2_3, PM/Replay.lean line 116. $)
  t2_3 $p |- ( ( p \/ ( q \/ r ) ) -> ( p \/ ( r \/ q ) ) ) $=
    ( wo wi ax-perm ax-sum ax-mp )
    BCDZCBDZEAIDAJDEBCFAIJGH $.

  $( t2_31: PM *2.31, Vol. I (1910) p. 109. Lean PM.t2_31, PM/Replay.lean line 120. $)
  t2_31 $p |- ( ( p \/ ( q \/ r ) ) -> ( ( p \/ q ) \/ r ) ) $=
    ( wo wn wi ax-assoc ax-perm df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_3 t2_06
    t2_05 )
    ABDZCDZABCDDZEZDZUBUAFZUEUDUCCTDZDZUEUFUCDZUGUBUFFZUHACBDDZEZUFDZUIUFUKDZULUJUFFZUMACBGULUMFZUNU
    MFZUKUFHUOULEZUMDZUPULUMIURUNEZUMDZUPUQUSUMUMULUNULULUNULJZUNULUJUFIZKLMUMJNUPUTUNUMIKLLOPUFUKHP
    UCUJDZULUIFZUJUCDZVCUBUJFZVEABCQVCVEFZVFVEFZUCUJHVGVCEZVEDZVHVCVEIVJVFEZVEDZVHVIVKVEVEVCVFVCVCVF
    VCJZVFVCUBUJIZKLMVEJNVHVLVFVEIKLLOPUJUCHPVFUNUIFZFZVCVDFZUBUJUFRVPVKVODZVQVFVOIVRVIVDDZVQVKVIVOV
    DVFVCVFVCVCVNVMLMVOUSUIDZVDUNUIIVTUQUIDZVDUSUQUIUIUNULUNULULVBVALMUIJNVDWAULUIIKLLNVQVSVCVDIKLLO
    PPUGUHFZUIUHFZUCUFHWBUGEZUHDZWCUGUHIWEUIEZUHDZWCWDWFUHUHUGUIUGUGUIUGJZUIUGUBUFIZKLMUHJNWCWGUIUHI
    KLLOPUFUCHPUFUAFZUGUEFZCTHWJUIUEFZFZWJWKFZUBUFUASWMWJEZWLDZWNWJWLIWPWOWKDZWNWOWOWLWKWOJWLWFUEDZW
    KUIUEIWRWDUEDZWKWFWDUEUEUIUGUIUGUGWIWHLMUEJNWKWSUGUEIKLLNWNWQWJWKIKLLOPPUCUADZUDFZUEUDFZUCUAHXAW
    TEZUDDZXBWTUDIXDUEEZUDDZXBXCXEUDUDWTUEWTWTUEWTJUEWTUBUAIKLZMUDJNXBXFUEUDIKLLOPUDWTFZUDUEFZUAUCHX
    HUDEZWTDZXIUDWTIXKXJUEDZXIXJXJWTUEXJJXGNXIXLUDUEIKLLOP $.

  $( t2_32: PM *2.32, Vol. I (1910) p. 110. Lean PM.t2_32, PM/Replay.lean line 124. $)
  t2_32 $p |- ( ( ( p \/ q ) \/ r ) -> ( p \/ ( q \/ r ) ) ) $=
    ( wo wi ax-perm ax-assoc t2_05 ax-mp t2_3 )
    ABDZCDZACBDDZEZLABCDDZEZLCKDZEZNKCFQMERNECABGLQMHIIMOENPEACBJLMOHII $.

  $( t2_36: PM *2.36, Vol. I (1910) p. 110. Lean PM.t2_36, PM/Replay.lean line 136. $)
  t2_36 $p |- ( ( q -> r ) -> ( ( p \/ q ) -> ( r \/ p ) ) ) $=
    ( wo wn wi ax-sum ax-perm ax-mp df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ABDZEZCADZDZBECDZEZDZBCFZQSFZFZUBTDZUCUDQACDZFZFZUGABCGRUHDZEZTDZUJUGFZTULDZUMUKTFZUOUHSFUPACHRU
    HSGIUMUOFZUPUOFZULTHUQUMEZUODZURUMUOJUTUPEZUODZURUSVAUOUOUMUPUMUMUPUMKZUPUMUKTJZLMNUOKOURVBUPUOJ
    LMMPITULHIUPUBUKDZUGFZFZUMUNFZUBUKTGVGVAVFDZVHUPVFJVIUSUNDZVHVAUSVFUNUPUMUPUMUMVDVCMNVFVEEZUGDZU
    NVEUGJVLUJEZUGDZUNVKVMUGUGVEUJVEUDEZUIDZUJUBVOUKUIUAUDUAUAUDUAKUDUABCJLMNZUKUKUIUKKUIUKQUHJLMOUJ
    VPUDUIJLMNUGKOUNVNUJUGJLMMOVHVJUMUNJLMMPIIUBTHIUCUGFZUCUFFZTUBHVRUCEZUGDZVSUCUGJWAVTUFDZVSVTVTUG
    UFVTKUGVOUEDZUFUBVOTUEVQTTUETKUETQSJLMOUFWCUDUEJLMOVSWBUCUFJLMMPI $.

  $( t2_37: PM *2.37, Vol. I (1910) p. 110. Lean PM.t2_37, PM/Replay.lean line 140. $)
  t2_37 $p |- ( ( q -> r ) -> ( ( q \/ p ) -> ( p \/ r ) ) ) $=
    ( wo wn wi ax-sum ax-perm t2_06 ax-mp df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    BADZEACDZDZBECDZEZDZBCFZRSFZFZUBTDZUCUDABDZSFZFZUGABCGUIUEFZUJUGFZRUHFUKBAHRUHSIJUHESDZTFZUBUMDZ
    UGFZFZUKULFZUBUMTGUQUNEZUPDZURUNUPKUTUKEZULDZURUSVAUPULUNUKUNUMEZTDZUKUMTKVDUIEZUEDZUKVCVETUEUMU
    IUMUMUIUMLUIUMUHSKMNZOTTUETLUETRSKMNZPUKVFUIUEKMNNOUPUOEZUGDZULUOUGKVJUJEZUGDZULVIVKUGUGUOUJUOUD
    EZUIDZUJUBVMUMUIUAUDUAUAUDUALUDUABCKMNOZVGPUJVNUDUIKMNOUGLPULVLUJUGKMNNPURVBUKULKMNNQJJUBTHJUCUG
    FZUCUFFZTUBHVPUCEZUGDZVQUCUGKVSVRUFDZVQVRVRUGUFVRLUGVMUEDZUFUBVMTUEVOVHPUFWAUDUEKMNPVQVTUCUFKMNN
    QJ $.

  $( t2_38: PM *2.38, Vol. I (1910) p. 110. Lean PM.t2_38, PM/Replay.lean line 145. $)
  t2_38 $p |- ( ( q -> r ) -> ( ( q \/ p ) -> ( r \/ p ) ) ) $=
    ( wi wo ax-sum ax-perm t2_05 ax-mp t2_06 )
    BCDZABEZCAEZDZDZKBAEZMDZDZKLACEZDZDZOABCFTNDZUAODSMDUBACGLSMHIKTNHIINQDZORDPLDUCBAGPLMJIKNQHII $.

  $( t2_4: PM *2.4, Vol. I (1910) p. 111. Lean PM.t2_4, PM/Replay.lean line 164. $)
  t2_4 $p |- ( ( p \/ ( p \/ q ) ) -> ( p \/ q ) ) $=
    ( wo wi t2_31 ax-taut t2_38 ax-mp t2_05 )
    AABCZCZAACZBCZDZKJDZAABEMJDZNODLADPAFBLAGHKMJIHH $.

  $( t2_41: PM *2.41, Vol. I (1910) p. 111. Lean PM.t2_41, PM/Replay.lean line 168. $)
  t2_41 $p |- ( ( q \/ ( p \/ q ) ) -> ( p \/ q ) ) $=
    ( wo wi ax-assoc ax-taut ax-sum ax-mp wn df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    BABCZCZABBCZCZDZRQDZBABETQDZUAUBDZSBDUCBFASBGHUCRIZTCZUEQCZDZDZUCUDDZUETQGUIUCIZUHCZUJUCUHJULUKU
    DCZUJUKUKUHUDUKKUHUFIZUGCZUDUFUGJUOUAIZUBCZUDUNUPUGUBUFUAUFUFUAUFKUAUFRTJLMNUGUGUBUGKUBUGRQJLMOU
    DUQUAUBJLMMOUJUMUCUDJLMMPHH $.

  $( t2_42: PM *2.42, Vol. I (1910) p. 111. Lean PM.t2_42, PM/Replay.lean line 172. $)
  t2_42 $p |- ( ( -. p \/ ( p -> q ) ) -> ( p -> q ) ) $=
    ( wn wo wi t2_4 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp )
    ACZNBDZDZOEZNABEZDZREZNBFQPCZODZTPOGUBSCZRDZTUAUCORPSNNORNHOOROHROABGIJZKLUEKTUDSRGIJJM $.

  $( t2_43: PM *2.43, Vol. I (1910) p. 111. Lean PM.t2_43, PM/Replay.lean line 176. $)
  t2_43 $p |- ( ( p -> ( p -> q ) ) -> ( p -> q ) ) $=
    ( wn wi wo t2_42 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACABDZEZNDZANDZNDZABFPOCZNEZRONGTQCZNEZRSUANNOQOOQOHQOANGIJKNHLRUBQNGIJJM $.

  $( t2_45: PM *2.45, Vol. I (1910) p. 111. Lean PM.t2_45, PM/Replay.lean line 180. $)
  t2_45 $p |- ( -. ( p \/ q ) -> -. p ) $=
    ( wn wo wi t2_2 t2_16 ax-mp df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp t2_17 )
    ACZCZABDZCZCZEZTQEZUACZCRCZDZUBUEUADZUFUCUGASEUCABFASGHUGCZUAQDZCZEZUCUGEZUCUBEZUKTQGUIUGEZUKEZU
    MUKEZUIUGGUOUNCZUKDZUPUNUKIURUMCZUKDZUPUQUSUKUKUNUMUNUJUGDZUMUIUGIZVAUCCZUBDZUMUJVCUGUBUIUCUIUIU
    CUIJUCUITQIKLMZUGUGUBUGJZUBUGRUAIKLZNUMVDUCUBIKLLMUKJNUPUTUMUKIKLLOHUKUNEZUKULEZUIUGPVHUKCZUNDZV
    IUKUNIVKVJULDZVIVJVJUNULVJJUNVAULVBVAVCUGDZULUJVCUGUGVEVFNULVMUCUGIKLLNVIVLUKULIKLLOHHUFCZCUHDZU
    GUFEZUBUDUEEZEZVORUAGVOCZUHUFDZCZEZVRVOEZVPVNUHEZEZWBUGUFGVTVOEZWBEZWEWBEZVTVOGWGWFCZWBDZWHWFWBI
    WJWECZWBDZWHWIWKWBWBWFWEWFWAVODZWEVTVOIZWMVPCZWDDZWEWAWOVOWDVTVPVTVTVPVTJVPVTUGUFIKLMVOVOWDVOJZW
    DVOVNUHIZKLNWEWPVPWDIKLLMWBJNWHWLWEWBIKLLOHWBWFEZWBWCEZVTVOPWSWBCZWFDZWTWBWFIXBXAWCDZWTXAXAWFWCX
    AJWFWMWCWNWMVRCZVODZWCWAXDVOVOVTVRVTUBCZVQDZVRUHXFUFVQUGUBVGMUFUFVQUFJZVQUFUDUEIZKLNVRXGUBVQIKLM
    WQNWCXEVRVOIKLLNWTXCWBWCIKLLOHHWDVPEZVOVPEZUGUFPXJWDCZVPDZXKWDVPIXMVSVPDZXKXLVSVPVPWDVOWDVOVOWRW
    QLMVPJNXKXNVOVPIKLLOHHVQUBEZUFUBEZRUAPXOVQCZUBDZXPVQUBIXRVNUBDZXPXQVNUBUBVQUFVQUFUFXIXHLMUBJNXPX
    SUFUBIKLLOHTQPH $.

  $( t2_46: PM *2.46, Vol. I (1910) p. 111. Lean PM.t2_46, PM/Replay.lean line 184. $)
  t2_46 $p |- ( -. ( p \/ q ) -> -. q ) $=
    ( wn wo wi ax-add t2_16 ax-mp df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp t2_17 t2_15 )
    BCZCZABDZCZCZEZUAREZUBCZCRDZUCSCUBDZUFUDUGBTEUDABFBTGHUGCZUBRDZCZEZUDUGEZUDUCEZUKUARGUIUGEZUKEZU
    MUKEZUIUGGUOUNCZUKDZUPUNUKIURUMCZUKDZUPUQUSUKUKUNUMUNUJUGDZUMUIUGIZVAUDCZUCDZUMUJVCUGUCUIUDUIUIU
    DUIJUDUIUARIKLMZUGUGUCUGJZUCUGSUBIKLZNUMVDUDUCIKLLMUKJNUPUTUMUKIKLLOHUKUNEZUKULEZUIUGPVHUKCZUNDZ
    VIUKUNIVKVJULDZVIVJVJUNULVJJUNVAULVBVAVCUGDZULUJVCUGUGVEVFNULVMUDUGIKLLNVIVLUKULIKLLOHHUFCZCUHDZ
    UGUFEZUCUEREZEZVORUBQVOCZUHUFDZCZEZVRVOEZVPVNUHEZEZWBUGUFGVTVOEZWBEZWEWBEZVTVOGWGWFCZWBDZWHWFWBI
    WJWECZWBDZWHWIWKWBWBWFWEWFWAVODZWEVTVOIZWMVPCZWDDZWEWAWOVOWDVTVPVTVTVPVTJVPVTUGUFIKLMVOVOWDVOJZW
    DVOVNUHIZKLNWEWPVPWDIKLLMWBJNWHWLWEWBIKLLOHWBWFEZWBWCEZVTVOPWSWBCZWFDZWTWBWFIXBXAWCDZWTXAXAWFWCX
    AJWFWMWCWNWMVRCZVODZWCWAXDVOVOVTVRVTUCCZVQDZVRUHXFUFVQUGUCVGMUFUFVQUFJZVQUFUERIZKLNVRXGUCVQIKLMW
    QNWCXEVRVOIKLLNWTXCWBWCIKLLOHHWDVPEZVOVPEZUGUFPXJWDCZVPDZXKWDVPIXMVSVPDZXKXLVSVPVPWDVOWDVOVOWRWQ
    LMVPJNXKXNVOVPIKLLOHHVQUCEZUFUCEZUBRQXOVQCZUCDZXPVQUCIXRVNUCDZXPXQVNUCUCVQUFVQUFUFXIXHLMUCJNXPXS
    UFUCIKLLOHUARPH $.

  $( t2_47: PM *2.47, Vol. I (1910) p. 112. Lean PM.t2_47, PM/Replay.lean line 188. $)
  t2_47 $p |- ( -. ( p \/ q ) -> ( -. p \/ q ) ) $=
    ( wn wo wi t2_2 t2_45 t2_06 ax-mp )
    ACZJBDZEZABDCZKEZJBFMJELNEABGMJKHII $.

  $( t2_48: PM *2.48, Vol. I (1910) p. 112. Lean PM.t2_48, PM/Replay.lean line 192. $)
  t2_48 $p |- ( -. ( p \/ q ) -> ( p \/ -. q ) ) $=
    ( wn wo wi ax-add t2_46 t2_06 ax-mp )
    BCZAJDZEZABDCZKEZAJFMJELNEABGMJKHII $.

  $( t2_49: PM *2.49, Vol. I (1910) p. 112. Lean PM.t2_49, PM/Replay.lean line 196. $)
  t2_49 $p |- ( -. ( p \/ q ) -> ( -. p \/ -. q ) ) $=
    ( wn wo wi t2_2 t2_45 t2_06 ax-mp )
    ACZJBCZDZEZABDCZLEZJKFNJEMOEABGNJLHII $.

  $( t2_5: PM *2.5, Vol. I (1910) p. 112. Lean PM.t2_5, PM/Replay.lean line 200. $)
  t2_5 $p |- ( -. ( p -> q ) -> ( -. p -> q ) ) $=
    ( wn wo wi t2_47 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZBDZCZNCBDZEZABEZCZNBEZEZNBFRPCZQDZUBPQGUDTCZUADZUBUCUEQUAPTOSOOSOHSOABGIJKKQQUAQHUAQNBGIJLUBU
    FTUAGIJJM $.

  $( t2_51: PM *2.51, Vol. I (1910) p. 112. Lean PM.t2_51, PM/Replay.lean line 204. $)
  t2_51 $p |- ( -. ( p -> q ) -> ( p -> -. q ) ) $=
    ( wn wo wi t2_48 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZBDZCZNBCZDZEZABEZCZAQEZEZNBFSPCZRDZUCPRGUEUACZUBDZUCUDUFRUBPUAOTOOTOHTOABGIJKKRRUBRHUBRAQGIJL
    UCUGUAUBGIJJM $.

  $( t2_52: PM *2.52, Vol. I (1910) p. 112. Lean PM.t2_52, PM/Replay.lean line 208. $)
  t2_52 $p |- ( -. ( p -> q ) -> ( -. p -> -. q ) ) $=
    ( wn wo wi t2_49 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZBDZCZNCBCZDZEZABEZCZNQEZEZNBFSPCZRDZUCPRGUEUACZUBDZUCUDUFRUBPUAOTOOTOHTOABGIJKKRRUBRHUBRNQGIJ
    LUCUGUAUBGIJJM $.

  $( t2_521: PM *2.521, Vol. I (1910) p. 112. Lean PM.t2_521, PM/Replay.lean line 212. $)
  t2_521 $p |- ( -. ( p -> q ) -> ( q -> p ) ) $=
    ( wi wn t2_52 t2_17 t2_05 ax-mp )
    ABCDZADBDCZCZIBACZCZABEJLCKMCBAFIJLGHH $.

  $( t2_53: PM *2.53, Vol. I (1910) p. 112. Lean PM.t2_53, PM/Replay.lean line 220. $)
  t2_53 $p |- ( ( p \/ q ) -> ( -. p -> q ) ) $=
    ( wn wi wo t2_12 t2_38 df-imp cv-refl cv-sym cv-trans cv-or cv-mp ax-mp )
    AACZCZDZABEZOBDZDZAFQRPBEZDZDZQTDZBAPGUCQCZUBEZUDQUBHUFUETEZUDUEUEUBTUEIUBRCZUAEZTRUAHUIUHSEZTUH
    UHUASUHIUAUASUAISUAOBHJKLTUJRSHJKKLUDUGQTHJKKMN $.

  $( t2_54: PM *2.54, Vol. I (1910) p. 112. Lean PM.t2_54, PM/Replay.lean line 225. $)
  t2_54 $p |- ( ( -. p -> q ) -> ( p \/ q ) ) $=
    ( wn wi wo t2_14 t2_38 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ACZCZADZPBDZABEZDZAFRQBEZTDZDZRUADZBQAGUDRCZUCEZUERUCHUGUFUAEZUEUFUFUCUAUFIUCUBCZTEZUAUBTHUJSCZT
    EZUAUIUKTTUBSUBUBSUBISUBPBHJKLTIMUAULSTHJKKMUEUHRUAHJKKNO $.

  $( t2_55: PM *2.55, Vol. I (1910) p. 112. Lean PM.t2_55, PM/Replay.lean line 229. $)
  t2_55 $p |- ( -. p -> ( ( p \/ q ) -> q ) ) $=
    ( wo wn wi t2_53 t2_04 ax-mp )
    ABCZADZBEEJIBEEABFIJBGH $.

  $( t2_56: PM *2.56, Vol. I (1910) p. 112. Lean PM.t2_56, PM/Replay.lean line 234. $)
  t2_56 $p |- ( -. q -> ( ( p \/ q ) -> p ) ) $=
    ( wn wo wi t2_55 ax-perm t2_06 ax-mp t2_05 )
    BCZBADZAEZEZKABDZAEZEZBAFMPEZNQEOLERABGOLAHIKMPJII $.

  $( t2_6: PM *2.6, Vol. I (1910) p. 112. Lean PM.t2_6, PM/Replay.lean line 244. $)
  t2_6 $p |- ( ( -. p -> q ) -> ( ( p -> q ) -> q ) ) $=
    ( wn wo wi ax-taut t2_05 ax-mp t2_38 t2_06 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZBDZBBDZEZSBEZEZRBEZABEZBEZEZTBEUCBFSTBGHUDUAEZUCUGEZBRBIRCBDZSCZTDZEZULUKBDZEZUJUNEZEZEZUHUIE
    ZUJULUNJURUMCZUQDZUSUMUQKVAUHCZUIDZUSUTVBUQUIUMUHUMUJCZULDZUHUJULKVEUDCZUADZUHVDVFULUAUJUDUJUJUD
    UJLUDUJRBKMNOZULULUAULLUAULSTKMNZPUHVGUDUAKMNNOUQUOCZUPDZUIUOUPKVKUCCZUGDZUIVJVLUPUGUOUCUOULCZUN
    DZUCULUNKVOUACZUBDZUCVNVPUNUBULUAVIOUNUNUBUNLUBUNSBKMNPUCVQUAUBKMNNOUPVDUNDZUGUJUNKVRVFUFDZUGVDV
    FUNUFVHUNUECZBDZUFUKVTBBSUESSUESLUESABKMNOBLPUFWAUEBKMNPUGVSUDUFKMNNPUIVMUCUGKMNNPUSVCUHUIKMNNQH
    H $.

  $( t2_61: PM *2.61, Vol. I (1910) p. 112. Lean PM.t2_61, PM/Replay.lean line 248. $)
  t2_61 $p |- ( ( p -> q ) -> ( ( -. p -> q ) -> q ) ) $=
    ( wn wo wi t2_6 t2_04 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ACZCBDZPBDZBEZEZABEZPBEZBEZEZRQBEZEZTUBUABEZEZUFABFTUFEZUHUFEZQRBGZUITCZUFDZUJTUFHZUMUHCZUFDZUJU
    LUOUFUFTUHTQCZSDZUHQSHURUBCZUGDZUHUQUSSUGQUBQQUBQIUBQPBHJKLZSRCZBDZUGRBHVCUACZBDZUGVBVDBBRUARRUA
    RIUARABHJKLZBIZMUGVEUABHJKKMUHUTUBUGHJKKLUFIMUJUPUHUFHJKKNORQBGOUITUDEZUKUIUMVHUNUMULUDDZVHULULU
    FUDULIUFVBUEDZUDRUEHVJVDUCDZUDVBVDUEUCVFUEUQBDZUCQBHVLUSBDZUCUQUSBBVAVGMUCVMUBBHJKKMUDVKUAUCHJKK
    MVHVITUDHJKKNO $.

  $( t2_62: PM *2.62, Vol. I (1910) p. 112. Lean PM.t2_62, PM/Replay.lean line 252. $)
  t2_62 $p |- ( ( p \/ q ) -> ( ( p -> q ) -> q ) ) $=
    ( wn wi wo t2_6 t2_53 t2_06 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp ax-mp )
    ACZBDZABDZBDZDZABEZTDZABFUBRDZUAUCDZABGUBQCBEZDZUFQBEZCZBEZDZUBUJDZDZDZUDUEDZUBUFUJHUNUGCZUMEZUO
    UGUMIUQUDCZUEEZUOUPURUMUEUGUDUGUBCZUFEZUDUBUFIVAUTREZUDUTUTUFRUTJZUFUFRUFJRUFQBIKLZMUDVBUBRIKLLN
    UMUKCZULEZUEUKULIVFUACZUCEZUEVEVGULUCUKUAUKUFCZUJEZUAUFUJIVJRCZTEZUAVIVKUJTUFRVDNUJSCZBEZTUIVMBB
    UHSUHUHSUHJSUHABIKLNBJMTVNSBIKLZMUAVLRTIKLLNULUTUJEZUCUBUJIVPUTTEZUCUTUTUJTVCVOMUCVQUBTIKLLMUEVH
    UAUCIKLLMUOUSUDUEIKLLOPP $.

  $( t2_621: PM *2.621, Vol. I (1910) p. 112. Lean PM.t2_621, PM/Replay.lean line 256. $)
  t2_621 $p |- ( ( p -> q ) -> ( ( p \/ q ) -> q ) ) $=
    ( wo wn wi t2_62 t2_04 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ABCZADBCZBEZEZABEZPBEZEZQUAEZSPTBEZEZUCABFSUCEZUEUCEZPQBGZUFSDZUCCZUGSUCHZUJUEDZUCCZUGUIULUCUCSU
    ESPDZRCZUEPRHUOUNUDCZUEUNUNRUDUNIRQDZBCZUDQBHURTDZBCZUDUQUSBBQTQQTQITQABHJKLZBIMUDUTTBHJKKMUEUPP
    UDHJKKLUCIMUGUMUEUCHJKKNOQPBGOUFSUBEZUHUFUJVBUKUJUIUBCZVBUIUIUCUBUIIUCUQUACZUBQUAHVDUSUACZUBUQUS
    UAUAVAUAIMUBVETUAHJKKMVBVCSUBHJKKNO $.

  $( t2_63: PM *2.63, Vol. I (1910) p. 112. Lean PM.t2_63, PM/Replay.lean line 260. $)
  t2_63 $p |- ( ( p \/ q ) -> ( ( -. p \/ q ) -> q ) ) $=
    ( wo wi wn t2_62 df-imp cv-refl cv-trans cv-neg cv-or cv-sym cv-mp )
    ABCZABDZBDZDZNAEBCZBDZDZABFQNEZPCZTNPGUBUASCZTUAUAPSUAHPOEZBCZSOBGUEREZBCZSUDUFBBORORRABGRHIJBHK
    SUGRBGLIIKTUCNSGLIIM $.

  $( t2_67: PM *2.67, Vol. I (1910) p. 112. Lean PM.t2_67, PM/Replay.lean line 264. $)
  t2_67 $p |- ( ( ( p \/ q ) -> q ) -> ( p -> q ) ) $=
    ( wo wi wn t2_54 t2_24 t2_06 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp ax-mp )
    AABCZDZQBDABDDAEZBDZQDZRABFATDZUARDZABGASEBCZDZUDQDZRDZDZUBUCDZAUDQHUHUEEZUGCZUIUEUGIUKUBEZUCCZU
    IUJULUGUCUEUBUESUDCZUBAUDIUNSTCZUBSSUDTSJUDUDTUDJTUDSBIKLZMUBUOATIKLLNUGUFEZRCZUCUFRIURUAEZRCZUC
    UQUSRRUFUAUFUDEZQCZUAUDQIVBTEZQCZUAVAVCQQUDTUPNQJMUAVDTQIKLLNRJMUCUTUARIKLLMUIUMUBUCIKLLOPPAQBHP $.

  $( t2_68: PM *2.68, Vol. I (1910) p. 113. Lean PM.t2_68, PM/Replay.lean line 268. $)
  t2_68 $p |- ( ( ( p -> q ) -> q ) -> ( p \/ q ) ) $=
    ( wi wn wo t2_67 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp t2_54 t2_05 ax-mp )
    ABCZBCZADZBCZCZRABEZCZSBEZBCZTCZUASBFUFUEDZTEZUAUETGUHRDZTEZUAUGUITTUERUEUDDZBEZRUDBGULQDZBEZRUK
    UMBBUDQUDUDQUDHQUDABGIJKBHLRUNQBGIJJKTHLUAUJRTGIJJMTUBCUAUCCABNRTUBOPP $.

  $( t2_8: PM *2.8, Vol. I (1910) p. 113. Lean PM.t2_8, PM/Replay.lean line 275. $)
  t2_8 $p |- ( ( q \/ r ) -> ( ( -. r \/ s ) -> ( q \/ s ) ) ) $=
    ( wn wo wi t2_53 ax-perm df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_38 )
    BDZCEZDACEZEZABEZDZEZUBSTFZFZRDAEZUCEZUDUCUGEZUHUHUIUIUHBAEZRAFZFZUIBAGUJDZUCFZULUIFZUJUCEZUNUBU
    JFZUPABHUCUJEZUPFZUQUPFZUCUJHUSURDZUPEZUTURUPIVBUQDZUPEZUTVAVCUPUPURUQURURUQURJUQURUBUJIKLMUPJNU
    TVDUQUPIKLLOPUJUCGPUNUMUGEZUIFZFZUNUOFZUGUMUCQVGUNDZVFEZVHUNVFIVJVIUOEZVHVIVIVFUOVIJVFVEDZUIEZUO
    VEUIIVMULDZUIEZUOVLVNUIUIVEULVEUMUKEZULUMUMUGUKUMJUGUGUKUGJUKUGRAIKLZNULVPUJUKIKLMUIJNUOVOULUIIK
    LLNVHVKUNUOIKLLOPPUCUGHZPUGUCHPVRPUKUEFZUHUDFZCRAQUGUAFZVTFZVSVTFZUCUGUAQWBWADZVTEZWCWAVTIWEVSDZ
    VTEZWCWDWFVTVTWAVSWAUGDZUAEZVSUGUAIWIUKDZUEEZVSWHWJUAUEUGUKVQMUAUAUEUAJUEUASTIKLZNVSWKUKUEIKLLMV
    TJNWCWGVSVTIKLLOPPUDUCUAEZFZUDUFFZUAUCHWNUDDZWMEZWOUDWMIWQWPUFEZWOWPWPWMUFWPJWMUCUEEZUFUCUCUAUEU
    CJWLNUFWSUBUEIKLNWOWRUDUFIKLLOP $.

  $( t2_85: PM *2.85, Vol. I (1910) p. 113. Lean PM.t2_85, PM/Replay.lean line 279. $)
  t2_85 $p |- ( ( ( p \/ q ) -> ( p \/ r ) ) -> ( p \/ ( q -> r ) ) ) $=
    ( wo wn wi ax-assoc df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp ax-add t2_05 t2_04
    t2_55 t2_54 t2_06 ax-sum )
    AABDZEZACDZDZEZBEZCDZDZDZUCUEFZABCFZDZFZAUGUDCDZDZDZUKUFAUPDZFZURUDACGUGUSDZURFZUTURFZUGAUPGVBVA
    EZURDZVCVAURHVEUTEZURDZVCVDVFURURVAUTVAVAUTVAIUTVAUFUSHJKLURIMVCVGUTURHJKKNOUQEZUJDZURUKFZVHEZEZ
    UJDZVIVLEZUJFZVMUQUJFZVOUPEZUIDZVPVQEZEZUIDZVRVTEZUIFZWAUPUIFZWCBUCFZWDABPUCCFZWEUMFZFZWEWDFZBUC
    CQUPUHUCDZUIFZFZWJWDFZFZWHWIFZUPWJUIRWNWLEZWMDZWOWLWMHWQWHEZWIDZWOWPWRWMWIWLWHWLVQWKDZWHUPWKHWTW
    FEZWGDZWHVQXAWKWGUPWFUPUPWFUPIWFUPUCCHJKLWKWJEZUIDZWGWJUIHXDWEEZUMDZWGXCXEUIUMWJWEWJWJWEWJIWEWJB
    UCHJKLZUIUIUMUIIUMUIBCHJKZMWGXFWEUMHJKKMWHXBWFWGHJKKLWMXCWDDZWIWJWDHXIXEWDDZWIXCXEWDWDXGWDIMWIXJ
    WEWDHJKKMWOWSWHWIHJKKNOOWBVREZUIDZFZWDWCFZVSVRUIFZFZXMVQUISWBVTXLDZXLFFZXPXMFZVTXLSXRXQXMFZFZXRX
    SFZWBXQXLRYAXREZXTDZYBXRXTHYDYCXSDZYBYCYCXTXSYCIXTXQEZXMDZXSXQXMHYGXPEZXMDZXSYFYHXMXMXQXPXQVTXOD
    ZXPVTVTXLXOVTIXLXLXOXLIZXOXLVRUIHZJKMXPYJVSXOHJKLXMIMXSYIXPXMHJKKMYBYEXRXSHJKKNOOWBXOFZVRWCFZFZX
    MXNFZWBVRUIRYOYMEZYNDZYPYMYNHYRXMEZXNDZYPYQYSYNXNYMXMYMWBEZXODZXMWBXOHUUBUUAXLDZXMUUAUUAXOXLUUAI
    XOXLXLYLYKKMXMUUCWBXLHJKKLYNXKWCDZXNVRWCHUUDWDEZWCDZXNXKUUEWCWCVRWDVRVRWDVRIZWDVRUPUIHJKLZWCIMXN
    UUFWDWCHJKKMYPYTXMXNHJKKNOOVTUITOVSUIFZVRFZWAVRFZVQUITUUJUUIEZVRDZUUKUUIVRHUUMWAEZVRDZUUKUULUUNV
    RVRUUIWAUUIWAWAVSUIHWAIKLUUGMUUKUUOWAVRHJKKNOUFUPFZWDUFUIFZFZFZVRVPFZUFUPUIUAUQVRUJFZFZUUTFZUUSU
    UTFZUQVRUJRUVCUVBEZUUTDZUVDUVBUUTHUVFUUSEZUUTDZUVDUVEUVGUUTUUTUVBUUSUVBVHUVADZUUSUQUVAHUVIUUPEZU
    URDZUUSVHUVJUVAUURUQUUPUQUQUUPUQIUUPUQUFUPHJKLUVAXKUJDZUURVRUJHUVLUUEUUQDZUURXKUUEUJUUQUUHUJUJUU
    QUJIUUQUJUFUIHJKMUURUVMWDUUQHJKKMUUSUVKUUPUURHJKKLUUTIMUVDUVHUUSUUTHJKKNOOVNVIEZUJDZFZVPVOFZVKVI
    UJFZFZUVPVHUJSVNVLUVODZUVOFFZUVSUVPFZVLUVOSUWAUVTUVPFZFZUWAUWBFZVNUVTUVORUWDUWAEZUWCDZUWEUWAUWCH
    UWGUWFUWBDZUWEUWFUWFUWCUWBUWFIUWCUVTEZUVPDZUWBUVTUVPHUWJUVSEZUVPDZUWBUWIUWKUVPUVPUVTUVSUVTVLUVRD
    ZUVSVLVLUVOUVRVLIUVOUVOUVRUVOIZUVRUVOVIUJHZJKMUVSUWMVKUVRHJKLUVPIMUWBUWLUVSUVPHJKKMUWEUWHUWAUWBH
    JKKNOOVNUVRFZVIVOFZFZUVPUVQFZVNVIUJRUWRUWPEZUWQDZUWSUWPUWQHUXAUVPEZUVQDZUWSUWTUXBUWQUVQUWPUVPUWP
    VNEZUVRDZUVPVNUVRHUXEUXDUVODZUVPUXDUXDUVRUVOUXDIUVRUVOUVOUWOUWNKMUVPUXFVNUVOHJKKLUWQUVNVODZUVQVI
    VOHUXGVPEZVODZUVQUVNUXHVOVOVIVPVIVIVPVIIZVPVIUQUJHZJKLVOIMUVQUXIVPVOHJKKMUWSUXCUVPUVQHJKKNOOVLUJ
    TOVKUJFZVIFZVMVIFZVHUJTUXMUXLEZVIDZUXNUXLVIHUXPVMEZVIDZUXNUXOUXQVIVIUXLVMUXLVMVMVKUJHVMIKLUXJMUX
    NUXRVMVIHJKKNOVPVJFZVIVJFZAUQUJUBUXSUXHVJDZUXTVPVJHUYAUVNVJDZUXTUXHUVNVJVJVPVIVPVIVIUXKUXJKLVJIM
    UXTUYBVIVJHJKKNOOUKUGAUIDZDZFZUKUOFZAUGUIGUYEUKEZUYDDZUYFUKUYDHUYHUYGUODZUYFUYGUYGUYDUOUYGIUYDUL
    EZUNDZUOUGUYJUYCUNUFULUFUFULUFIULUFUCUEHJKLAAUIUMAIXHMMUOUYKULUNHJKMUYFUYIUKUOHJKKNO $.

  $( t2_86: PM *2.86, Vol. I (1910) p. 113. Lean PM.t2_86, PM/Replay.lean line 283. $)
  t2_86 $p |- ( ( ( p -> q ) -> ( p -> r ) ) -> ( p -> ( q -> r ) ) ) $=
    ( wn wo wi t2_85 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ADZBEZOCEZFZOBCFZEZFZABFZACFZFZASFZFZOBCGUARDZTEZUFRTHUHUDDZUEEZUFUGUITUERUDRPDZQEZUDPQHULUBDZUC
    EZUDUKUMQUCPUBPPUBPIUBPABHJKLQQUCQIUCQACHJKMUDUNUBUCHJKKLTTUETIUETASHJKMUFUJUDUEHJKKN $.

  $( t3_1: PM *3.1, Vol. I (1910) p. 116. Lean PM.t3_1, PM/Replay.lean line 287. $)
  t3_1 $p |- ( ( p /\ q ) -> -. ( -. p \/ -. q ) ) $=
    ( wn wo wi wa t2_08 df-imp cv-refl df-and cv-sym cv-trans cv-neg cv-or cv-mp )
    ACBCDCZPEZABFZPEZPGQPCZPDZSPPHUARCZPDZSTUBPPPRPPRPIZRPABJKLMUDNSUCRPHKLLO $.

  $( t3_11: PM *3.11, Vol. I (1910) p. 116. Lean PM.t3_11, PM/Replay.lean line 291. $)
  t3_11 $p |- ( -. ( -. p \/ -. q ) -> ( p /\ q ) ) $=
    ( wn wo wi wa t2_08 df-imp cv-refl df-and cv-sym cv-trans cv-or cv-mp )
    ACBCDCZOEZOABFZEZOGPOCZODZROOHTSQDZRSSOQSIOOQOIQOABJKLMRUAOQHKLLN $.

  $( t3_12: PM *3.12, Vol. I (1910) p. 116. Lean PM.t3_12, PM/Replay.lean line 295. $)
  t3_12 $p |- ( ( -. p \/ -. q ) \/ ( p /\ q ) ) $=
    ( wn wo wa t2_11 cv-refl df-and cv-sym cv-trans cv-or cv-mp )
    ACBCDZMCZDMABEZDMFMMNOMGNNONGONABHIJKL $.

  $( t3_13: PM *3.13, Vol. I (1910) p. 116. Lean PM.t3_13, PM/Replay.lean line 299. $)
  t3_13 $p |- ( -. ( p /\ q ) -> ( -. p \/ -. q ) ) $=
    ( wn wo wi wa t3_11 t2_16 df-imp cv-refl df-and cv-sym cv-trans cv-or cv-neg cv-mp ax-mp t2_17
    t2_15 )
    ACBCDZCZUACZCZEZABFZCZTEZUCCZCUBDZUDUHUCDZUIUBUBEZUJUAUEEZUKABGUAUAEZUKEZULUKEZUAUAHUNUMCZUKDZUO
    UMUKIUQULCZUKDZUOUPURUKUKUMULUMUBUADZULUAUAIUTUBUEDZULUBUBUAUEUBJUAUAUEUAJUEUAABKLMZNULVAUAUEILM
    MOUKJNUOUSULUKILMMPQUJCZUCUBDZCZEZUKUJEZUKUCUCEZEZVFUBUBHVDUJEZVFEZVIVFEZVDUJHVKVJCZVFDZVLVJVFIV
    NVICZVFDZVLVMVOVFVFVJVIVJVEUJDZVIVDUJIZVQUKCZVHDZVIVEVSUJVHVDUKVDVDUKVDJUKVDUBUBILMOZUJUJVHUJJZV
    HUJUCUCILMZNVIVTUKVHILMMOVFJNVLVPVIVFILMMPQVFVJEZVFVGEZVDUJRWDVFCZVJDZWEVFVJIWGWFVGDZWEWFWFVJVGW
    FJVJVQVGVRVQVSUJDZVGVEVSUJUJWAWBNVGWIUKUJILMMNWEWHVFVGILMMPQQUICZCVCDZUJUIEZWJVCEZWKVHUHUBEZEZWM
    UBUCSWLWMEZWOWMEZUJUIHWPWLCZWMDZWQWLWMIWSWOCZWMDZWQWRWTWMWMWLWOWLVCUIDZWOUJUIIXBVHCZWNDZWOVCXCUI
    WNUJVHWCOUIUIWNUIJZWNUIUHUBIZLMNWOXDVHWNILMMOWMJNWQXAWOWMILMMPQWKCZCZXGDZWMWKEZXGWJUJFZEZXIWJUJG
    XICZXGWKFZEZXLXIEZXGWKGXMXMEZXIXIEZEZXOXPEZXIXIRXSXQCZXRDZXTXQXRIYBXOCZXPDZXTYAYCXRXPXQXOXQXMCZX
    MDZXOXMXMIYFYEXNDZXOYEYEXMXNYEJXMXMXNXMJXNXMXGWKKLMNXOYGXMXNILMMOXRXMXIDZXPXIXIIYHXLCZXIDZXPXMYI
    XIXIXIXLXIXHXKDZXLXHXHXGXKXHJXGXGXKXGJXKXGWJUJKLMNXLYKXGXKILMOXIJZNXPYJXLXIILMMNXTYDXOXPILMMPQQX
    GXGEZWKWKEZEZXIXJEZWKWKRYOYMCZYNDZYPYMYNIYRXMXJDZYPYQXMYNXJYMXIYMXIXIXGXGIYLMOYNXGWKDZXJWKWKIYTW
    MCZWKDZXJXGUUAWKWKWKWMWKWKWMWKJZWMWKWJVCIZLMOUUCNXJUUBWMWKILMMNYPYSXIXJILMMPQQWMWLEZWKWLEZUJUIRU
    UEUUAWLDZUUFWMWLIUUGXGWLDZUUFUUAXGWLWLWMWKWMWKWKUUDUUCMOWLJNUUFUUHWKWLILMMPQQWNUDEZUIUDEZUAUCRUU
    IWNCZUDDZUUJWNUDIUULWJUDDZUUJUUKWJUDUDWNUIWNUIUIXFXEMOUDJNUUJUUMUIUDILMMPQUDUBTEZEZUDUGEZUBTRUUO
    UDCZUUNDZUUPUDUUNIUURUUQUGDZUUPUUQUUQUUNUGUUQJUUNUCTDZUGUBTIUUTUFCZTDZUGUCUVATTUBUFUAUEVBOOTJNUG
    UVBUFTILMMNUUPUUSUDUGILMMPQ $.

  $( t3_14: PM *3.14, Vol. I (1910) p. 116. Lean PM.t3_14, PM/Replay.lean line 303. $)
  t3_14 $p |- ( ( -. p \/ -. q ) -> -. ( p /\ q ) ) $=
    ( wn wo wi wa t3_1 t2_16 df-imp cv-refl df-and cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_15
    t2_17 )
    ACBCDZCZCZCZUAEZTABFZCZEZUCUCCZDZUDUHUADZUIUBUBEZUJUEUAEZUKABGUAUAEZUKEZULUKEZUAUAHUNUMCZUKDZUOU
    MUKIUQULCZUKDZUOUPURUKUKUMULUMUBUADZULUAUAIUTUFUADZULUBUFUAUAUAUEUAUAUEUAJZUEUAABKLMNZVBOULVAUEU
    AILMMNUKJOUOUSULUKILMMPQUJCZUCUBDZCZEZUKUJEZUKUDEZVGUAUBRVEUJEZVGEZVIVGEZVEUJHVKVJCZVGDZVLVJVGIV
    NVICZVGDZVLVMVOVGVGVJVIVJVFUJDZVIVEUJIZVQUKCZUDDZVIVFVSUJUDVEUKVEVEUKVEJUKVEUBUBILMNZUJUJUDUJJZU
    DUJUCUAILMZOVIVTUKUDILMMNVGJOVLVPVIVGILMMPQVGVJEZVGVHEZVEUJSWDVGCZVJDZWEVGVJIWGWFVHDZWEWFWFVJVHW
    FJVJVQVHVRVQVSUJDZVHVFVSUJUJWAWBOVHWIUKUJILMMOWEWHVGVHILMMPQQUICZCVDDZUJUIEZWJVDEZWKUDUBUHEZEZWM
    UCUAHWLWMEZWOWMEZUJUIHWPWLCZWMDZWQWLWMIWSWOCZWMDZWQWRWTWMWMWLWOWLVDUIDZWOUJUIIXBUDCZWNDZWOVDXCUI
    WNUJUDWCNUIUIWNUIJZWNUIUBUHIZLMOWOXDUDWNILMMNWMJOWQXAWOWMILMMPQWKCZCZXGDZWMWKEZWJUJFZXGEZXIWJUJG
    XGWKFZXICZEZXLXIEZXGWKGXNXNEZXIXIEZEZXOXPEZXIXISXSXQCZXRDZXTXQXRIYBXOCZXPDZXTYAYCXRXPXQXOXQXNCZX
    NDZXOXNXNIYFXMCZXNDZXOYEYGXNXNXNXMXNXNXMXNJZXMXNXGWKKLMNYIOXOYHXMXNILMMNXRXNXIDZXPXIXIIYJXLCZXID
    ZXPXNYKXIXIXIXLXIXKCZXGDZXLXHYMXGXGXGXKXGXGXKXGJZXKXGWJUJKLMNYOOXLYNXKXGILMNXIJZOXPYLXLXIILMMOXT
    YDXOXPILMMPQQXGXGEZWKWKEZEZXIXJEZWKWKSYSYQCZYRDZYTYQYRIUUBXNXJDZYTUUAXNYRXJYQXIYQXIXIXGXGIYPMNYR
    XGWKDZXJWKWKIUUDWMCZWKDZXJXGUUEWKWKWKWMWKWKWMWKJZWMWKWJVDIZLMNUUGOXJUUFWMWKILMMOYTUUCXIXJILMMPQQ
    WMWLEZWKWLEZUJUISUUIUUEWLDZUUJWMWLIUUKXGWLDZUUJUUEXGWLWLWMWKWMWKWKUUHUUGMNWLJOUUJUULWKWLILMMPQQW
    NUDEZUIUDEZUCUASUUMWNCZUDDZUUNWNUDIUUPWJUDDZUUNUUOWJUDUDWNUIWNUIUIXFXEMNUDJOUUNUUQUIUDILMMPQUDTU
    BEZEZUDUGEZTUBSUUSXCUURDZUUTUDUURIUVAXCUGDZUUTXCXCUURUGXCJUURUAUBDZUGTUBIUVCUAUFDZUGUAUAUBUFVBVC
    OUGUVDTUFILMMOUUTUVBUDUGILMMPQ $.

  $( t3_2: PM *3.2, Vol. I (1910) p. 116. Lean PM.t3_2, PM/Replay.lean line 307. $)
  t3_2 $p |- ( p -> ( q -> ( p /\ q ) ) ) $=
    ( wn wo wa wi t3_12 t2_32 df-imp cv-refl df-and cv-sym cv-trans cv-or cv-neg cv-mp ax-mp )
    ACZBCZDZABEZDZABUAFZFZABGTTCZDZRSUEDZDZFZUBUDFZRSUEHUIUFCZUHDZUJUFUHIULUBCZUDDZUJUKUMUHUDUFUBTTU
    EUATJUEUEUAUEJUAUEABKLMZNOUHRUCDZUDRRUGUCRJUGSUADZUCSSUEUASJUONUCUQBUAILMNUDUPAUCILMNUJUNUBUDILM
    MPQ $.

  $( t3_21: PM *3.21, Vol. I (1910) p. 116. Lean PM.t3_21, PM/Replay.lean line 311. $)
  t3_21 $p |- ( q -> ( p -> ( p /\ q ) ) ) $=
    ( wa wi t3_2 wn wo t2_04 df-imp cv-refl df-and cv-sym cv-trans cv-or cv-neg cv-mp ax-mp )
    ABABCZDZDZBARDZDZABEABAFZBFZGFZDZDZBAUEDZDZDZTUBDZABUEHUJUGFZUIGZUKUGUIIUMTFZUBGZUKULUNUIUBUGTUG
    UCUFGZTAUFIUPUCSGZTUCUCUFSUCJZUFUDUEGZSBUEIUSUDRGZSUDUDUERUDJZUEUERUEJRUEABKLMZNSUTBRILMMNTUQASI
    LMMOUIUDUHGZUBBUHIVCUDUAGZUBUDUDUHUAVAUHUCUEGZUAAUEIVEUCRGZUAUCUCUERURVBNUAVFARILMMNUBVDBUAILMMN
    UKUOTUBILMMPQ $.

  $( t3_22: PM *3.22, Vol. I (1910) p. 116. Lean PM.t3_22, PM/Replay.lean line 315. $)
  t3_22 $p |- ( ( p /\ q ) -> ( q /\ p ) ) $=
    ( wn wo wa wi ax-perm t2_16 ax-mp t3_14 df-imp cv-refl df-and cv-sym cv-trans cv-neg cv-or
    cv-mp t3_13 t2_17 t2_03 )
    ACZBCZDZCZUCUBDZEZCZABEZBAEZFZUEUFCZFZUHULCZCZUECZDZUMUNUEECZUQUQURUEUOFZUQUNUDFZUSUPUODZUTVACZC
    ZVAUNUPFZVCUMVDUFUDFZUMUPULDZVEVFCZCZVFUMVHVEUMUCUBGUFUDHZIVFVGECZUMVHFZVFUHFZVJUEUFJZVGVHDZVJFZ
    VLVJFZVFVGJVOVNCZVJDZVPVNVJKVRVLCZVJDZVPVQVSVJVJVNVLVNVGUHDZVLVGVGVHUHVGLZVGUGVGVGUGWBUGVGUEUFMZ
    NOPQVLWAVFUHKZNOPVJLQVPVTVLVJKNOORIVJVNFZVJVKFZVFVGSWEVJCZVNDZWFVJVNKWHWGVKDZWFWGWGVNVKWGLVNUMCZ
    VHDZVKVGWJVHVHVFUMVFVFUMVFLZUMVFUEULKZNOPZVHLQVKWKUMVHKNOQWFWIVJVKKNOORIIUHVFFZVHVFFZUEUFSZWOUHC
    ZVFDZWPUHVFKZWSVHCZVFDZWPWRXAVFVFUHVHUGVGUGVGVGWCWBOPPWLQWPXBVHVFKNOORIUMVEFZVFVEFZUFUDTXCWJVEDZ
    XDUMVEKXEVGVEDZXDWJVGVEVEUMVFUMVFVFWMWLOPVELQXDXFVFVEKNOORIVIIUEULHIVBUQCZFZVDVCFZUQVAFXHUOUPGUQ
    VAHIXHUQVCFZFZXHXIFZVBUQUAXKXHCZXJDZXLXHXJKXNXMXIDZXLXMXMXJXIXMLXJXGVCDZXIUQVCKXPVDCZVCDZXIXGXQV
    CVCUQVDUQUQVDUQLZVDUQUNUPKZNOPVCLQXIXRVDVCKNOOQXLXOXHXIKNOORIIUEUNEZCZVAFZVCVAFZUEUNSYCYBCZVADZY
    DYBVAKYFVCCZVADZYDYEYGVAVAYBVCYAVBYAVBVBUEUNMVBLOPPVALZQYDYHVCVAKNOORIUSUTFZVAUTFZUNUDTYJUSCZUTD
    ZYKUSUTKYMVBUTDZYKYLVBUTUTUSVAUSVAVAUEUOKZYIOPUTLQYKYNVAUTKNOORIUNUDHIVAUQFZUSUQFZUPUOGYPVBUQDZY
    QVAUQKYRYLUQDZYQVBYLUQUQVAUSVAVAUSYIUSVAYONOPXSQYQYSUSUQKNOORIUNUEJIUNUESIVDUMFZUQUMFZUEULTYTXQU
    MDZUUAVDUMKUUBXGUMDZUUAXQXGUMUMVDUQVDUQUQXTXSOPUMLQUUAUUCUQUMKNOORIVLUMUHFZVMVLWAUUDWDWAWJUHDZUU
    DVGWJUHUHWNUHLQUUDUUEUMUHKNOORIWOUHUKFZWQWOWSUUFWTWSWRUKDZUUFWRWRVFUKWRLVFUICZUJDZUKUPUUHULUJUEU
    IUEUEUIUELUIUEABMNOPULULUJULLUJULBAMNOQUKUUIUIUJKNOQUUFUUGUHUKKNOORI $.

  $( t3_24: PM *3.24, Vol. I (1910) p. 117. Lean PM.t3_24, PM/Replay.lean line 319. $)
  t3_24 $p |- -. ( p /\ -. p ) $=
    ( wn wo wa t2_11 t3_14 ax-mp )
    ABZHBCAHDBHEAHFG $.

  $( t3_26: PM *3.26, Vol. I (1910) p. 117. Lean PM.t3_26, PM/Replay.lean line 325. $)
  t3_26 $p |- ( ( p /\ q ) -> p ) $=
    ( wi wa t2_02 wn wo t2_31 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp ax-mp t2_53 df-and
    )
    ABACZCZABDZACZBAEZAFZBFZGZFZFZAGZTUBCZTUIUCUGACZTUICZUFAGZUKTUMUCUMTUMCZTUMUCUMUNTUMUCUDUEAGZGZU
    MCZUNUDUEAHUQUPFZUMGZUNUPUMIUSTFZUMGZUNURUTUMUMUPTUPUDSGZTUDUDUOSUDJUOUOSUOJSUOBAIKLMTVBASIKLNZU
    MJMUNVATUMIKLLZOPUMUQCZUMUNCZUPUMEVEUMFZUQGZVFUMUQIVHVGUNGZVFVGVGUQUNVGJVDMVFVIUMUNIKLLOZPPVJPPU
    FAQPUIUPUICZCZUKULCZUPUIEZVLUIFZVKGZVMUIVKIZVPUKFZULGZVMVOVRVKULUIUKUIUIUKUIJZUKUIUGAIKLNVKURUIG
    ZULUPUIIZWAUTUIGZULURUTUIUIVCVTMULWCTUIIKLLMVMVSUKULIKLLOPPVLUIUJCZVNVLVPWDVQVPVOUJGZWDVOVOVKUJV
    OJVKWAUJWBWAUTUBGZUJURUTUIUBVCUIUAFZAGZUBUHWGAAUGUAUGUGUAUGJUAUGABRKLNAJMUBWHUAAIKLMUJWFTUBIKLLM
    WDWEUIUJIKLLOPP $.

  $( t3_27: PM *3.27, Vol. I (1910) p. 117. Lean PM.t3_27, PM/Replay.lean line 329. $)
  t3_27 $p |- ( ( p /\ q ) -> q ) $=
    ( wa wi t3_22 t3_26 t2_05 ax-mp )
    ABCZBACZDZIBDZABEJBDKLDBAFIJBGHH $.

  $( t3_31: PM *3.31, Vol. I (1910) p. 117. Lean PM.t3_31, PM/Replay.lean line 338. $)
  t3_31 $p |- ( ( p -> ( q -> r ) ) -> ( ( p /\ q ) -> r ) ) $=
    ( wi wn wo wa t2_08 df-imp cv-refl cv-trans cv-or cv-sym cv-mp t2_31 t2_05 ax-mp t2_53 df-and
    cv-neg )
    ABCDZDZAEZBEZFZEZCDZDZUBABGZCDZDZUBUECFZDZUHUBUCUDCFZFZDZUMUBUBDZUPUBHUQUBEZUBFZUPUBUBIUSURUOFZU
    PURURUBUOURJUBUCUAFUOAUAIUCUCUAUNUCJUAUNUNBCIUNJKLKLUPUTUBUOIMKKNUOULDUPUMDUCUDCOUBUOULPQQULUGDU
    MUHDUECRUBULUGPQQUGUJDZUHUKDUJUJDZVAUJHVBUJEZUJFZVAUJUJIVDUGEZUJFZVAVCVEUJUJUJUGUJUIEZCFZUGUICIV
    HUFEZCFZUGVGVICCUIUFUIUFUFABSUFJKTCJLUGVJUFCIMKKTUJJLVAVFUGUJIMKKNUBUGUJPQQ $.

  $( t3_33: PM *3.33, Vol. I (1910) p. 118. Lean PM.t3_33, PM/Replay.lean line 357. $)
  t3_33 $p |- ( ( ( p -> q ) /\ ( q -> r ) ) -> ( p -> r ) ) $=
    ( wi wa t2_06 wn wo t3_31 df-imp cv-refl cv-sym cv-trans cv-neg cv-or df-and cv-mp ax-mp )
    ABDZBCDZACDZDZDZSTEZUADZABCFAGZBHZBGCHZUFCHZDZDZUGUHEZUIDZDZUCUEDZUGUHUIIUNUKGZUMHZUOUKUMJUQUCGZ
    UEHZUOUPURUMUEUKUCUKUGGZUJHZUCUGUJJVASGZUBHZUCUTVBUJUBUGSUGUGSUGKSUGABJLMNZUJUHGZUIHZUBUHUIJVFTG
    ZUAHZUBVEVGUIUAUHTUHUHTUHKTUHBCJLMNZUIUIUAUIKUAUIACJLMZOUBVHTUAJLMMOUCVCSUBJLMMNUMULGZUIHZUEULUI
    JVLUDGZUAHZUEVKVMUIUAULUDULUTVEHZGZUDUGUHPVPVBVGHZGZUDVOVQUTVBVEVGVDVIONUDVRSTPLMMNVJOUEVNUDUAJL
    MMOUOUSUCUEJLMMQR $.

  $( t3_34: PM *3.34, Vol. I (1910) p. 118. Lean PM.t3_34, PM/Replay.lean line 361. $)
  t3_34 $p |- ( ( ( q -> r ) /\ ( p -> q ) ) -> ( p -> r ) ) $=
    ( wi wa t2_05 wn wo t3_31 df-imp cv-refl cv-sym cv-trans cv-neg cv-or df-and cv-mp ax-mp )
    BCDZABDZACDZDZDZSTEZUADZABCFBGCHZAGZBHZUGCHZDZDZUFUHEZUIDZDZUCUEDZUFUHUIIUNUKGZUMHZUOUKUMJUQUCGZ
    UEHZUOUPURUMUEUKUCUKUFGZUJHZUCUFUJJVASGZUBHZUCUTVBUJUBUFSUFUFSUFKSUFBCJLMNZUJUHGZUIHZUBUHUIJVFTG
    ZUAHZUBVEVGUIUAUHTUHUHTUHKTUHABJLMNZUIUIUAUIKUAUIACJLMZOUBVHTUAJLMMOUCVCSUBJLMMNUMULGZUIHZUEULUI
    JVLUDGZUAHZUEVKVMUIUAULUDULUTVEHZGZUDUFUHPVPVBVGHZGZUDVOVQUTVBVEVGVDVIONUDVRSTPLMMNVJOUEVNUDUAJL
    MMOUOUSUCUEJLMMQR $.

  $( t3_35: PM *3.35, Vol. I (1910) p. 118. Lean PM.t3_35, PM/Replay.lean line 365. $)
  t3_35 $p |- ( ( p /\ ( p -> q ) ) -> q ) $=
    ( wi wa t2_27 wn wo t3_31 df-imp cv-refl cv-sym cv-trans cv-neg cv-or df-and cv-mp ax-mp )
    AABCZBCZCZARDZBCZABEAAFZBGZBCZCZAUDDZBCZCZTUBCZAUDBHUIUFFZUHGZUJUFUHIULTFZUBGZUJUKUMUHUBUFTUFUCU
    EGZTAUEIUOUCSGZTUCUCUESUCJZUEUDFZBGZSUDBIUSRFZBGZSURUTBBUDRUDUDRUDJRUDABIKLMZBJZNSVARBIKLLNTUPAS
    IKLLMUHUGFZBGZUBUGBIVEUAFZBGZUBVDVFBBUGUAUGUCURGZFZUAAUDOVIUCUTGZFZUAVHVJUCUCURUTUQVBNMUAVKAROKL
    LMVCNUBVGUABIKLLNUJUNTUBIKLLPQ $.

  $( t3_4: PM *3.4, Vol. I (1910) p. 118. Lean PM.t3_4, PM/Replay.lean line 369. $)
  t3_4 $p |- ( ( p /\ q ) -> ( p -> q ) ) $=
    ( wn wo wi wa t2_51 t2_16 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_17 t2_15
    df-and )
    ACZBDZCZTBCZDZCZCZEZABFZABEZEZUFCZCUBCZDZUGULCZCUFDZUMUEULEZUOUICZAUCEZEZUPABGUBUDEZUPEZUSUPEZUB
    UDHVAUTCZUPDZVBUTUPIVDUSCZUPDZVBVCVEUPUPUTUSUTULUDDZUSUBUDIVGUQCZURDZUSULVHUDURUBUQUAUIUAUAUIUAJ
    UIUAABIKLZMMUDUDURUDJURUDAUCIKLNUSVIUQURIKLLMUPJNVBVFUSUPIKLLOPUOCZUFULDZCZEZUPUOEZUPUNUFEZEZVNU
    EULHVLUOEZVNEZVQVNEZVLUOHVSVRCZVNDZVTVRVNIWBVQCZVNDZVTWAWCVNVNVRVQVRVMUODZVQVLUOIZWEUPCZVPDZVQVM
    WGUOVPVLUPVLVLUPVLJUPVLUEULIKLMZUOUOVPUOJZVPUOUNUFIKLZNVQWHUPVPIKLLMVNJNVTWDVQVNIKLLOPVNVREZVNVO
    EZVLUOQWLVNCZVRDZWMVNVRIWOWNVODZWMWNWNVRVOWNJVRWEVOWFWEWGUODZVOVMWGUOUOWIWJNVOWQUPUOIKLLNWMWPVNV
    OIKLLOPPUMCZCVKDZUOUMEZVPUKULEZEZWSULUFRWSCZVKUMDZCZEZXBWSEZWTWRVKEZEZXFUOUMHXDWSEZXFEZXIXFEZXDW
    SHXKXJCZXFDZXLXJXFIXNXICZXFDZXLXMXOXFXFXJXIXJXEWSDZXIXDWSIZXQWTCZXHDZXIXEXSWSXHXDWTXDXDWTXDJWTXD
    UOUMIKLMWSWSXHWSJZXHWSWRVKIZKLNXIXTWTXHIKLLMXFJNXLXPXIXFIKLLOPXFXJEZXFXGEZXDWSQYCXFCZXJDZYDXFXJI
    YFYEXGDZYDYEYEXJXGYEJXJXQXGXRXQXBCZWSDZXGXEYHWSWSXDXBXDVPCZXADZXBVKYJUMXAUOVPWKMUMUMXAUMJZXAUMUK
    ULIZKLNXBYKVPXAIKLMYANXGYIXBWSIKLLNYDYGXFXGIKLLOPPXHWTEZWSWTEZUOUMQYNXHCZWTDZYOXHWTIYQXCWTDZYOYP
    XCWTWTXHWSXHWSWSYBYALMWTJNYOYRWSWTIKLLOPPXAUGEZUMUGEZUBUFQYSXACZUGDZYTXAUGIUUBWRUGDZYTUUAWRUGUGX
    AUMXAUMUMYMYLLMUGJNYTUUCUMUGIKLLOPUGUEUAEZEZUGUJEZUEUAQUUEUGCZUUDDZUUFUGUUDIUUHUUGUJDZUUFUUGUUGU
    UDUJUUGJUUDUFUADZUJUEUAIUUJUHCZUIDZUJUFUUKUAUIUEUHUEUEUHUEJUHUEABSKLMVJNUJUULUHUIIKLLNUUFUUIUGUJ
    IKLLOP $.

  $( t3_41: PM *3.41, Vol. I (1910) p. 118. Lean PM.t3_41, PM/Replay.lean line 373. $)
  t3_41 $p |- ( ( p -> r ) -> ( ( p /\ q ) -> r ) ) $=
    ( wa wi t3_26 wn wo t2_06 df-imp cv-refl df-and cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ABDZAEZACEZSCEZEZABFAGBGHGZAEZUAUDCEZEZEZTUCEZUDACIUHUEGZUGHZUIUEUGJUKTGZUCHZUIUJULUGUCUETUEUDGZ
    AHZTUDAJUOSGZAHZTUNUPAAUDSUDUDSUDKSUDABLMNOZAKPTUQSAJMNNOUGUAGZUFHZUCUAUFJUTUSUBHZUCUSUSUFUBUSKU
    FUNCHZUBUDCJVBUPCHZUBUNUPCCURCKPUBVCSCJMNNPUCVAUAUBJMNNPUIUMTUCJMNNQR $.

  $( t3_42: PM *3.42, Vol. I (1910) p. 118. Lean PM.t3_42, PM/Replay.lean line 377. $)
  t3_42 $p |- ( ( q -> r ) -> ( ( p /\ q ) -> r ) ) $=
    ( wa wi t3_27 wn wo t2_06 df-imp cv-refl df-and cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ABDZBEZBCEZSCEZEZABFAGBGHGZBEZUAUDCEZEZEZTUCEZUDBCIUHUEGZUGHZUIUEUGJUKTGZUCHZUIUJULUGUCUETUEUDGZ
    BHZTUDBJUOSGZBHZTUNUPBBUDSUDUDSUDKSUDABLMNOZBKPTUQSBJMNNOUGUAGZUFHZUCUAUFJUTUSUBHZUCUSUSUFUBUSKU
    FUNCHZUBUDCJVBUPCHZUBUNUPCCURCKPUBVCSCJMNNPUCVAUAUBJMNNPUIUMTUCJMNNQR $.

  $( t3_45: PM *3.45, Vol. I (1910) p. 119. Lean PM.t3_45, PM/Replay.lean line 381. $)
  t3_45 $p |- ( ( p -> q ) -> ( ( p /\ r ) -> ( q /\ r ) ) ) $=
    ( wn wo wi wa t2_16 t2_06 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_17 df-and
    )
    ADZCDZEZDZDZBDUAEZDZEZDTBEZDZFZABFZACGZBCGZFZFZUHUGFZUJUEUBFZUCUFFZFZUPUEUBHUKBUAFZAUAFZFZFZUSUP
    FZABUAIUHUFUBEZFZVEUGFZUPFZFZVCVDFZUHVEUGIVIVFDZVHEZVJVFVHJVLVCDZVDEZVJVKVMVHVDVFVCVFUIVEEZVCUHV
    EJVOUKDZVBEZVCUIVPVEVBUHUKUHUHUKUHKUKUHABJLMNZVEUTDZVAEZVBUFVSUBVAUEUTUEUEUTUEKUTUEBUAJLMNUBUBVA
    UBKVAUBAUAJLMOVBVTUTVAJLMOVCVQUKVBJLMMNVHVGDZUPEZVDVGUPJWBUSDZUPEZVDWAWCUPUPVGUSVGVEDZUGEZUSVEUG
    JWFUQDZUREZUSWEWGUGURVEUQVEVEUQVEKUQVEUEUBJLMNUGUGURUGKURUGUCUFJLMOUSWHUQURJLMMNUPKOVDWDUSUPJLMM
    OVJVNVCVDJLMMPQQUHUGHQUJUPFZUJUOFZUHUGRWIUJDZUPEZWJUJUPJWLWKUOEZWJWKWKUPUOWKKUPUIUGEZUOUHUGJWNVP
    UNEZUOUIVPUGUNVRUGULDZUMEZUNUDWPUFUMUCULUCUCULUCKULUCACSLMNUFUFUMUFKUMUFBCSLMOUNWQULUMJLMOUOWOUK
    UNJLMMOWJWMUJUOJLMMPQ $.

  $( t4_1: PM *4.1, Vol. I (1910) p. 122. Lean PM.t4_1, PM/Replay.lean line 385. $)
  t4_1 $p |- ( ( p -> q ) <-> ( -. q -> -. p ) ) $=
    ( wn wi wb t2_17 t2_16 wa t3_2 wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    BCACDZABDZDZUATEZABFUATDZUBUCDZABGUDUBUDUBHZDZDZUDUEDZUDUBIUHUDCZUGJZUIUDUGKUKUJUEJZUIUJUJUGUEUJ
    LUGUBCZUFJZUEUBUFKUNUMUCJZUEUMUMUFUCUMLUFUJUMJCZUCUDUBMZUPUFUCUPUPUFUPLUFUPUQNOUCUFUATPNOOQUEUOU
    BUCKNOOQUIULUDUEKNOORSS $.

  $( t4_13: PM *4.13, Vol. I (1910) p. 122. Lean PM.t4_13, PM/Replay.lean line 393. $)
  t4_13 $p |- ( p <-> -. -. p ) $=
    ( wn wi wb t2_14 t2_12 wa t3_2 wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    ABBZACZASDZAEASCZTUACZAFUBTUBTGZCZCZUBUCCZUBTHUFUBBZUEIZUGUBUEJUIUHUCIZUGUHUHUEUCUHKUETBZUDIZUCT
    UDJULUKUAIZUCUKUKUDUAUKKUDUHUKIBZUAUBTLZUNUDUAUNUNUDUNKUDUNUOMNUAUDASOMNNPUCUMTUAJMNNPUGUJUBUCJM
    NNQRR $.

  $( t4_2: PM *4.2, Vol. I (1910) p. 122. Lean PM.t4_2, PM/Replay.lean line 401. $)
  t4_2 $p |- ( p <-> p ) $=
    ( wi wb t2_08 wn wo wa t3_2 df-imp cv-refl cv-sym cv-trans cv-neg df-and cv-or df-iff cv-mp
    ax-mp )
    AABZAACZADZSSTBZUAAEAFZUCUCUCGZBZBZSUBBZUCUCHUFUCEZUEFZUGUCUEIUISEZUBFZUGUHUJUEUBUCSUCUCSUCJSUCA
    AIKLMZUEUHUDFZUBUCUDIUMUJTFZUBUHUJUDTULUDUHUHFZEZTUCUCNUPSSGZTUPUJUJFZEZUQUOURUHUJUHUJULULOMUQUS
    SSNKLTUQAAPKLLOUBUNSTIKLLOUGUKSUBIKLLQRR $.

  $( t4_21: PM *4.21, Vol. I (1910) p. 122. Lean PM.t4_21, PM/Replay.lean line 406. $)
  t4_21 $p |- ( ( p <-> q ) <-> ( q <-> p ) ) $=
    ( wb wi wa t3_22 wn wo df-imp df-and cv-refl cv-sym cv-trans df-iff cv-neg cv-or cv-mp t3_2
    ax-mp )
    BACZABCZDZUATCZBADZABDZEZUEUDEZDZUBUDUEFUHUFGZUGHZUBUFUGIUJTGZUAHZUBUIUKUGUAUFTUFUDGZUEGZHGZTUDU
    EJZUOUFTUOUOUFUOKUFUOUPLMTUFBANLMMZOUGUNUMHGZUAUEUDJZURUGUAURURUGURKUGURUSLMUAUGABNLMMZPUBULTUAI
    LMMQUATDZUBUCDZUGUFDZVAUEUDFVCUGGZUFHZVAUGUFIVEUAGZTHZVAVDVFUFTUGUAUTOUQPVAVGUATILMMQVAUBVAUBEZD
    ZDZVAVBDZVAUBRVJVAGZVIHZVKVAVIIVMVLVBHZVKVLVLVIVBVLKVIUBGZVHHZVBUBVHIVPVOUCHZVBVOVOVHUCVOKVHVLVO
    HGZUCVAUBJZVRVHUCVRVRVHVRKVHVRVSLMUCVHUATNLMMPVBVQUBUCILMMPVKVNVAVBILMMQSS $.

  $( t4_24: PM *4.24, Vol. I (1910) p. 123. Lean PM.t4_24, PM/Replay.lean line 414. $)
  t4_24 $p |- ( p <-> ( p /\ p ) ) $=
    ( wa wi wb t3_26 wn wo t3_2 t2_43 df-imp cv-refl df-and cv-sym cv-trans cv-or cv-neg cv-mp
    ax-mp df-iff )
    AABZACZATDZAAEAAFZUCGFZCZUAUBCZAATCZCZUEAAHAUECZUECZUHUECZAUDIUJUIFZUEGZUKUIUEJUMUHFZUEGZUKULUNU
    EUEUIUHUIUCUEGZUHAUEJUPUCUGGZUHUCUCUEUGUCKZUEUCUDGZUGAUDJZUSUCTGZUGUCUCUDTURUDUDTUDKTUDAALMNZOUG
    VAATJMNZNOUHUQAUGJMNNPUEKOUKUOUHUEJMNNQRUSUDFZAGZUSVEBZCZCZUEUFCZUSVEHVHUSFZVGGZVIUSVGJVKUEFZUFG
    ZVIVJVLVGUFUSUEUSUSUEUSKUEUSUTMNPVGVEFZVFGZUFVEVFJVOUAFZUBGZUFVNVPVFUBVEUAVETFZAGZUAVDVRAAUDTVBP
    AKOUAVSTAJMNPZVFVJVNGZFZUBUSVELWBUGUABZUBWBUGFZVPGZFZWCWAWEVJWDVNVPUSUGVCPVTOPWCWFUGUALMNUBWCATS
    MNNOUFVQUAUBJMNNOVIVMUEUFJMNNQRR $.

  $( t4_25: PM *4.25, Vol. I (1910) p. 123. Lean PM.t4_25, PM/Replay.lean line 418. $)
  t4_25 $p |- ( p <-> ( p \/ p ) ) $=
    ( wo wi wb ax-taut ax-add wa t3_2 wn df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    AABZACZASDZAEASCZTUACZAAFUBTUBTGZCZCZUBUCCZUBTHUFUBIZUEBZUGUBUEJUIUHUCBZUGUHUHUEUCUHKUETIZUDBZUC
    TUDJULUKUABZUCUKUKUDUAUKKUDUHUKBIZUAUBTLZUNUDUAUNUNUDUNKUDUNUOMNUAUDASOMNNPUCUMTUAJMNNPUGUJUBUCJ
    MNNQRR $.

  $( t4_3: PM *4.3, Vol. I (1910) p. 123. Lean PM.t4_3, PM/Replay.lean line 427. $)
  t4_3 $p |- ( ( p /\ q ) <-> ( q /\ p ) ) $=
    ( wa wi wb t3_22 t3_2 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp ax-mp )
    BACZABCZDZTSEZBAFTSDZUAUBDZABFUCUAUCUACZDZDZUCUDDZUCUAGUGUCHZUFIZUHUCUFJUJUIUDIZUHUIUIUFUDUIKUFU
    AHZUEIZUDUAUEJUMULUBIZUDULULUEUBULKUEUIULIHZUBUCUALZUOUEUBUOUOUEUOKUEUOUPMNUBUETSOMNNPUDUNUAUBJM
    NNPUHUKUCUDJMNNQRR $.

  $( t4_31: PM *4.31, Vol. I (1910) p. 123. Lean PM.t4_31, PM/Replay.lean line 436. $)
  t4_31 $p |- ( ( p \/ q ) <-> ( q \/ p ) ) $=
    ( wo wi wb ax-perm wa t3_2 wn df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp ax-mp )
    BACZABCZDZTSEZBAFTSDZUAUBDZABFUCUAUCUAGZDZDZUCUDDZUCUAHUGUCIZUFCZUHUCUFJUJUIUDCZUHUIUIUFUDUIKUFU
    AIZUECZUDUAUEJUMULUBCZUDULULUEUBULKUEUIULCIZUBUCUALZUOUEUBUOUOUEUOKUEUOUPMNUBUETSOMNNPUDUNUAUBJM
    NNPUHUKUCUDJMNNQRR $.

  $( t4_33: PM *4.33, Vol. I (1910) p. 123. Lean PM.t4_33, PM/Replay.lean line 444. $)
  t4_33 $p |- ( ( ( p \/ q ) \/ r ) <-> ( p \/ ( q \/ r ) ) ) $=
    ( wo wi wb t2_31 t2_32 wa t3_2 wn df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    ABCDDZABDCDZEZUBUAFZABCGUBUAEZUCUDEZABCHUEUCUEUCIZEZEZUEUFEZUEUCJUIUEKZUHDZUJUEUHLULUKUFDZUJUKUK
    UHUFUKMUHUCKZUGDZUFUCUGLUOUNUDDZUFUNUNUGUDUNMUGUKUNDKZUDUEUCNZUQUGUDUQUQUGUQMUGUQUROPUDUGUBUAQOP
    PRUFUPUCUDLOPPRUJUMUEUFLOPPSTT $.

  $( t4_5: PM *4.5, Vol. I (1910) p. 125. Lean PM.t4_5, PM/Replay.lean line 452. $)
  t4_5 $p |- ( ( p /\ q ) <-> -. ( -. p \/ -. q ) ) $=
    ( wn wo wb wa t4_2 wi df-iff df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACBCDCZREZABFZREZRGSRRHZUBFZUARRIUCUBCZUDDZCZUAUBUBJUFTRHZRTHZFZUAUFUGCZUHCZDZCZUIUEULUDUJUDUKUB
    UGUBRCZRDZUGRRKZUOTCZRDZUGUNUQRRRTRRTRLZTRABJMNZOUSPUGURTRKMNNOUBUHUBUOUHUPUOUNTDZUHUNUNRTUNLUTP
    UHVARTKMNNOPOUIUMUGUHJMNUAUITRIMNNNQ $.

  $( t4_51: PM *4.51, Vol. I (1910) p. 125. Lean PM.t4_51, PM/Replay.lean line 456. $)
  t4_51 $p |- ( -. ( p /\ q ) <-> ( -. p \/ -. q ) ) $=
    ( wn wo wa wb t2_11 wi t2_14 t3_2 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp
    ax-add df-and ax-taut df-iff )
    ACBCDZCZCZCZUCDZCZUDUEDZCZDZCZULDZABEZCZUCFZUGUIEZUMUIUQUDGUEUCHZUIUQHZUCIUGUSHZURUSHZUGUIJUTUHU
    SDZVAUGUSKVBURCZUSDZVAUHVCUSUSUGURUGUGURUGLURUGUEUCKMNOUSLPVAVDURUSKMNNQRRULUMHZUQUMHZULULSVEULC
    ZUMDZVFULUMKVHUQCZUMDZVFVGVIUMUMULUQULULUQULLUQULUGUITMNOUMLPVFVJUQUMKMNNQRUMULHZUMUPHZULUAVKUMC
    ZULDZVLUMULKVNVMUPDZVLVMVMULUPVMLULUOUCHZUCUOHZEZUPULVPCZVQCZDZCZVRUKWAUHVSUJVTUGVPUGUOCZUCDZVPU
    FWCUCUCUEUOUDUNUDUDUNUDLZUNUDABTMNOZOUCLPVPWDUOUCKMNOUIVQUIUDUODZVQUDUDUEUOWEWFPVQWGUCUOKMNOPOVR
    WBVPVQTMNUPVRUOUCUBMNPVLVOUMUPKMNNQR $.

  $( t4_54: PM *4.54, Vol. I (1910) p. 125. Lean PM.t4_54, PM/Replay.lean line 460. $)
  t4_54 $p |- ( ( -. p /\ q ) <-> -. ( p \/ -. q ) ) $=
    ( wn wo wa wb wi t2_54 t2_16 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_53 t3_2
    t2_08 df-and df-iff )
    ACZCBCZDZCZCZAUDDZCZDZUICZUFDZEZUCBEZUIFZUIUFGZUMUCUDGZUHGZUPAUDHUEUHGZUPGZURUPGZUEUHIUTUSCZUPDZ
    VAUSUPJVCURCZUPDZVAVBVDUPUPUSURUSUFUHDZURUEUHJVFUQCZUHDZURUFVGUHUHUEUQUEUEUQUEKUQUEUCUDJLMZNUHKO
    URVHUQUHJLMMNUPKOVAVEURUPJLMMPQUFUIGZUPUMGZUHUQGZVJAUDRUHUEGZVJGZVLVJGZUHUEIVNVMCZVJDZVOVMVJJVQV
    LCZVJDZVOVPVRVJVJVMVLVMUIUEDZVLUHUEJVTUIUQDZVLUIUIUEUQUIKZVIOVLWAUHUQJLMMNVJKOVOVSVLVJJLMMPQUJUL
    UMGZGZVJVKGZUJULSWDUJCZWCDZWEUJWCJWGVJCZVKDZWEWFWHWCVKUJVJUJUJVJUJKVJUJUFUIJLMNWCULCZUMDZVKULUMJ
    WKUPCZUMDZVKWJWLUMUMULUPULULUPULKUPULUIUFJLMNUMKOVKWMUPUMJLMMOWEWIVJVKJLMMPQQWFWJDZCZWOGZUMUOGZW
    OTWPWOCZWODZWQWOWOJWSUMCZUODZWQWRWTWOUOWOUMWOWOUMWOKUMWOUJULUALMNWOUNUIGZUIUNGZEZUOWOXBCZXCCZDZC
    ZXDWNXGWFXEWJXFUJXBUJUNCZUIDZXBUGXIUIUIUFUNUFUFUNUFKUNUFUCBUALMZNWBOXBXJUNUIJLMNULXCULUKUNDZXCUK
    UKUFUNUKKXKOXCXLUIUNJLMNONXDXHXBXCUALMUOXDUNUIUBLMOWQXAUMUOJLMMPQ $.

  $( t4_55: PM *4.55, Vol. I (1910) p. 125. Lean PM.t4_55, PM/Replay.lean line 464. $)
  t4_55 $p |- ( -. ( -. p /\ q ) <-> ( p \/ -. q ) ) $=
    ( wn wo wa wb wi t2_53 t2_16 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp ax-mp ax-perm
    t2_54 t2_08 t3_2 df-and df-iff )
    ABCZDZCZACZCUDDZCZCZDZUGBEZCZUEFZUIUFGZUKUEUGUDGZGZUOAUDHUEUHGZUOGZUQUOGZUEUHIUSURCZUODZUTURUOJV
    BUQCZUODZUTVAVCUOUOURUQURUFUHDZUQUEUHJVEUFUPDZUQUFUFUHUPUFKZUHUHUPUHKUPUHUGUDJLMZNUQVFUEUPJLMMOU
    OKNUTVDUQUOJLMMPQUJUFDZUKGZUOUKGZUJUFRVJVICZUKDZVKVIUKJVMUOCZUKDZVKVLVNUKUKVIUOVIVIUOVIKUOVIUIUF
    JLMOUKKNVKVOUOUKJLMMPQUJCZUEDZUKUNGZUJUEGZVQUPUEGZVSAUDSUIUEDZVSGZVTVSGZUIUEHWBWACZVSDZWCWAVSJWE
    VTCZVSDZWCWDWFVSVSWAVTWAUPCZUEDZVTUIWHUEUEUHUPVHOUEKZNVTWIUPUEJLMOVSKNWCWGVTVSJLMMPQVQVQGZVSVQGZ
    VQTWKVQCZVQDZWLVQVQJWNVSCZVQDZWLWMWOVQVQVQVSVQVQVSVQKZVSVQUJUEJLMOWQNWLWPVSVQJLMMPQVQUKVQUKEZGZG
    ZVQVRGZVQUKUAWTWMWSDZXAVQWSJXBWMVRDZXAWMWMWSVRWMKWSUKCZWRDZVRUKWRJXEXDUNDZVRXDXDWRUNXDKWRWMXDDZC
    ZUNVQUKUBXHUMUEGZUEUMGZEZUNXHXICZXJCZDZCZXKXGXNWMXLXDXMVQXIVQUMCZUEDZXIVPXPUEUEUJUMUIULUIUIULUIK
    ULUIUGBUBLMOZOWJNXIXQUMUEJLMOUKXJUKUFUMDZXJUFUFUJUMVGXRNXJXSUEUMJLMONOXKXOXIXJUBLMUNXKUMUEUCLMMN
    VRXFUKUNJLMMNXAXCVQVRJLMMPQQ $.

  $( t4_6: PM *4.6, Vol. I (1910) p. 126. Lean PM.t4_6, PM/Replay.lean line 468. $)
  t4_6 $p |- ( ( p -> q ) <-> ( -. p \/ q ) ) $=
    ( wn wo wb wi t4_2 wa df-iff df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACBDZREZABFZREZRGSRRFZUBHZUARRIUCUBCZUDDZCZUAUBUBJUFTRFZRTFZHZUAUFUGCZUHCZDZCZUIUEULUDUJUDUKUBUG
    UBRCZRDZUGRRKZUOTCZRDZUGUNUQRRRTRRTRLZTRABKMNZOUSPUGURTRKMNNOUBUHUBUOUHUPUOUNTDZUHUNUNRTUNLUTPUH
    VARTKMNNOPOUIUMUGUHJMNUAUITRIMNNNQ $.

  $( t4_62: PM *4.62, Vol. I (1910) p. 126. Lean PM.t4_62, PM/Replay.lean line 472. $)
  t4_62 $p |- ( ( p -> -. q ) <-> ( -. p \/ -. q ) ) $=
    ( wn t4_6 )
    ABCD $.

  $( t4_63: PM *4.63, Vol. I (1910) p. 126. Lean PM.t4_63, PM/Replay.lean line 476. $)
  t4_63 $p |- ( -. ( p -> -. q ) <-> ( p /\ q ) ) $=
    ( wa wn wo wb wi t4_5 df-iff df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ABCZADBDZEZDZFZASGZDZRFZABHUBRUAGZUARGZCZUERUAIUHUFDZUGDZEZDZUEUFUGJULUDRGZRUDGZCZUEULUMDZUNDZEZ
    DZUOUKURUIUPUJUQUFUMUFRDZUAEZUMRUAKVAUDDZREZUMUTVBUARRUDRUAUDABJZTUCTTUCTLUCTASKMNONZOUAUARUALRU
    AVDMNZPUMVCUDRKMNNOUGUNUGUADZREZUNUARKVHUTUDEZUNVGUTRUDUARVFOVEPUNVIRUDKMNNOPOUOUSUMUNJMNUEUOUDR
    IMNNNQ $.

  $( t4_64: PM *4.64, Vol. I (1910) p. 126. Lean PM.t4_64, PM/Replay.lean line 480. $)
  t4_64 $p |- ( ( -. p -> q ) <-> ( p \/ q ) ) $=
    ( wo wn wi wb t2_53 t2_54 wa t3_2 df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    ABCZADBEZEZUATFZABGUATEZUBUCEZABHUDUBUDUBIZEZEZUDUEEZUDUBJUHUDDZUGCZUIUDUGKUKUJUECZUIUJUJUGUEUJL
    UGUBDZUFCZUEUBUFKUNUMUCCZUEUMUMUFUCUMLUFUJUMCDZUCUDUBMZUPUFUCUPUPUFUPLUFUPUQNOUCUFUATPNOOQUEUOUB
    UCKNOOQUIULUDUEKNOORSS $.

  $( t4_66: PM *4.66, Vol. I (1910) p. 126. Lean PM.t4_66, PM/Replay.lean line 488. $)
  t4_66 $p |- ( ( -. p -> -. q ) <-> ( p \/ -. q ) ) $=
    ( wn t4_64 )
    ABCD $.

  $( t4_67: PM *4.67, Vol. I (1910) p. 126. Lean PM.t4_67, PM/Replay.lean line 492. $)
  t4_67 $p |- ( -. ( -. p -> -. q ) <-> ( -. p /\ q ) ) $=
    ( wn wo wi wa wb t4_2 t2_08 df-imp cv-refl cv-sym cv-trans cv-neg cv-or df-and df-iff cv-mp
    ax-mp ax-add ax-taut )
    ACZCBCZDZCZCZUEDZCZUHDZCZUJDZUBUCEZCZUBBFZGZUJUKUEUEGZUJUEHUJUJEZUPUJEZUJIUQUJCZUJDZURUJUJJUTUPC
    ZUJDZURUSVAUJUJUJUPUJUEUEEZVCFZUPUJVCCZVEDZCZVDUIVFUHVEUHVEUGVCUGUGVCUGKVCUGUEUEJLMNZVHONVDVGVCV
    CPLMUPVDUEUEQLMNUJKOURVBUPUJJLMMRSUJUJTSUKUJEZUKUOEZUJUAVIUKCZUJDZVJUKUJJVLVKUODZVJVKVKUJUOVKKUJ
    UMUNEZUNUMEZFZUOUJVNCZVOCZDZCZVPUIVSUHVQUHVRUGVNUGUMCZUNDZVNUFWAUEUNUEUMUDULUDUDULUDKULUDUBUCJLM
    NZNUEUEUNUEKUNUEUBBPLMZOVNWBUMUNJLMNUGVOUGUNCZUMDZVOUFWEUEUMUEUNWDNWCOVOWFUNUMJLMNONVPVTVNVOPLMU
    OVPUMUNQLMOVJVMUKUOJLMMRS $.

  $( t4_8: PM *4.8, Vol. I (1910) p. 127. Lean PM.t4_8, PM/Replay.lean line 497. $)
  t4_8 $p |- ( ( p -> -. p ) <-> -. p ) $=
    ( wn wi wb t2_02 t2_01 wa t3_2 wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    ABZASCZCZTSDZASETSCZUAUBCZAFUCUAUCUAGZCZCZUCUDCZUCUAHUGUCBZUFIZUHUCUFJUJUIUDIZUHUIUIUFUDUIKUFUAB
    ZUEIZUDUAUEJUMULUBIZUDULULUEUBULKUEUIULIBZUBUCUALZUOUEUBUOUOUEUOKUEUOUPMNUBUETSOMNNPUDUNUAUBJMNN
    PUHUKUCUDJMNNQRR $.

  $( t4_81: PM *4.81, Vol. I (1910) p. 127. Lean PM.t4_81, PM/Replay.lean line 506. $)
  t4_81 $p |- ( ( -. p -> p ) <-> p ) $=
    ( wn wi wb t2_02 t2_18 wa t3_2 wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    AABZACZCZTADZSAETACZUAUBCZAFUCUAUCUAGZCZCZUCUDCZUCUAHUGUCBZUFIZUHUCUFJUJUIUDIZUHUIUIUFUDUIKUFUAB
    ZUEIZUDUAUEJUMULUBIZUDULULUEUBULKUEUIULIBZUBUCUALZUOUEUBUOUOUEUOKUEUOUPMNUBUETAOMNNPUDUNUAUBJMNN
    PUHUKUCUDJMNNQRR $.

  $( t5_11: PM *5.11, Vol. I (1910) p. 129. Lean PM.t5_11, PM/Replay.lean line 514. $)
  t5_11 $p |- ( ( p -> q ) \/ ( -. p -> q ) ) $=
    ( wi wn wo t2_5 t2_54 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ABCZDZADZBCZCZPSEZABFRBEZDZRDBEZCZUBUDEZCZTUACZUBUDGUGUEDZUFEZUHUEUFHUJTDZUAEZUHUIUKUFUAUETUEUCD
    ZUDEZTUCUDHUNQDZSEZTUMUOUDSUCQUBPUBUBPUBIPUBABHJKZLLUDUDSUDISUDRBHJKZMTUPQSHJKKLUBPUDSUQURMMUHUL
    TUAHJKKNO $.

  $( t5_12: PM *5.12, Vol. I (1910) p. 129. Lean PM.t5_12, PM/Replay.lean line 518. $)
  t5_12 $p |- ( ( p -> q ) \/ ( p -> -. q ) ) $=
    ( wi wn wo t2_51 t2_54 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp )
    ABCZDZABDZCZCZPSEZABFADZBEZDZUBREZCZUCUEEZCZTUACZUCUEGUHUFDZUGEZUIUFUGHUKTDZUAEZUIUJULUGUAUFTUFU
    DDZUEEZTUDUEHUOQDZSEZTUNUPUESUDQUCPUCUCPUCIPUCABHJKZLLUEUESUEISUEARHJKZMTUQQSHJKKLUCPUESURUSMMUI
    UMTUAHJKKNO $.

  $( t5_13: PM *5.13, Vol. I (1910) p. 129. Lean PM.t5_13, PM/Replay.lean line 522. $)
  t5_13 $p |- ( ( p -> q ) \/ ( q -> p ) ) $=
    ( wn wo wi t2_521 t2_54 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp ax-add ax-taut
    )
    ACBDZBCADZDZTDZABEZBAEZDZTUAUBCZUCEZTABFRCZSEZTEZUFTEZRSGUIUHCZTDZUJUHTHULUFCZTDZUJUKUMTTUHUFUHU
    GCZSDZUFUGSHUPUECZUCDZUFUOUQSUCUGUERUBRRUBRIUBRABHJKZLLSSUCSIUCSBAHJKZMUFURUEUCHJKKLTIMUJUNUFTHJ
    KKNOTTPOUATEZUAUDEZTQVAUACZTDZVBUATHVDVCUDDZVBVCVCTUDVCIRUBSUCUSUTMMVBVEUAUDHJKKNO $.

  $( t5_14: PM *5.14, Vol. I (1910) p. 129. Lean PM.t5_14, PM/Replay.lean line 526. $)
  t5_14 $p |- ( ( p -> q ) \/ ( q -> r ) ) $=
    ( wn wo wi ax-add t2_2 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t2_32 ax-assoc )
    BDZADZBEZCEEZABFZBCFZEZSUAEZCEZUBBUAFZUGTBGUFUGFZUHUGFZUFCHUIUFDZUGEZUJUFUGIULUHDZUGEZUJUKUMUGUG
    UFUHUFUFUHUFJUHUFBUAIKLMUGJNUJUNUHUGIKLLOPSUACQPUBUASCEZEZFZUBUEFZSUACRUQUBDZUPEZURUBUPIUTUSUEEZ
    URUSUSUPUEUSJUAUCUOUDUAUAUCUAJUCUAABIKLUOUOUDUOJUDUOBCIKLNNURVAUBUEIKLLOP $.

  $( t5_25: PM *5.25, Vol. I (1910) p. 130. Lean PM.t5_25, PM/Replay.lean line 530. $)
  t5_25 $p |- ( ( p \/ q ) <-> ( ( p -> q ) -> q ) ) $=
    ( wi wo wb t2_68 t2_62 wa t3_2 wn df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    ABCBCZABDZCZUATEZABFUATCZUBUCCZABGUDUBUDUBHZCZCZUDUECZUDUBIUHUDJZUGDZUIUDUGKUKUJUEDZUIUJUJUGUEUJ
    LUGUBJZUFDZUEUBUFKUNUMUCDZUEUMUMUFUCUMLUFUJUMDJZUCUDUBMZUPUFUCUPUPUFUPLUFUPUQNOUCUFUATPNOOQUEUOU
    BUCKNOOQUIULUDUEKNOORSS $.

  $( t5_4: PM *5.4, Vol. I (1910) p. 130. Lean PM.t5_4, PM/Replay.lean line 539. $)
  t5_4 $p |- ( ( p -> ( p -> q ) ) <-> ( p -> q ) ) $=
    ( wi wb t2_02 t2_43 wa t3_2 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp )
    ABCZATCZCZUATDZATEUATCZUBUCCZABFUDUBUDUBGZCZCZUDUECZUDUBHUHUDIZUGJZUIUDUGKUKUJUEJZUIUJUJUGUEUJLU
    GUBIZUFJZUEUBUFKUNUMUCJZUEUMUMUFUCUMLUFUJUMJIZUCUDUBMZUPUFUCUPUPUFUPLUFUPUQNOUCUFUATPNOOQUEUOUBU
    CKNOOQUIULUDUEKNOORSS $.

  $( t5_62: PM *5.62, Vol. I (1910) p. 130. Lean PM.t5_62, PM/Replay.lean line 547. $)
  t5_62 $p |- ( ( ( p /\ q ) \/ -. q ) <-> ( p \/ -. q ) ) $=
    ( wn wo wa wb wi t2_62 t2_68 t3_2 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp ax-mp
    ax-add df-and ax-taut df-iff )
    ACBCZDZCZUCDZCZAUCDZDZCZUHCZUFDZCZDZCZUODZABEZUCDZUHFZUIULEZUPUHAUCGZUCGZGZUTAUCHVBUHGZVCUTGZAUC
    IUIULUTGZGZVDVEGZUIULJVGUJVFDZVHUIVFKVIVDCZVEDZVHUJVJVFVEUIVDUIVBCZUHDZVDUGVLUHUHUFVBUFVACZUCDZV
    BUEVNUCUCUDVAUDUDVAUDLVAUDAUCKMNOUCLZPVBVOVAUCKMNZOUHLZPVDVMVBUHKMNOVFUMUTDZVEULUTKVSVCCZUTDZVEU
    MVTUTUTULVCULUKVBDZVCUKUKUFVBUKLZVQPVCWBUHVBKMNOUTLPVEWAVCUTKMNNPVHVKVDVEKMNNQRRUOUPGZUTUPGZUOUO
    SWDUOCZUPDZWEUOUPKWGUTCZUPDZWEWFWHUPUPUOUTUOUOUTUOLUTUOUIULTMNOUPLPWEWIUTUPKMNNQRUPUOGZUPUSGZUOU
    AWJUPCZUODZWKUPUOKWMWLUSDZWKWLWLUOUSWLLUOURUHGZUHURGZEZUSUOWOCZWPCZDZCZWQUNWTUJWRUMWSUIWOUIURCZU
    HDZWOUGXBUHUHUFURUEUQUCUCUEUEUQUELUQUEABTMNVPPZOVRPWOXCURUHKMNOULWPULUKURDZWPUKUKUFURWCXDPWPXEUH
    URKMNOPOWQXAWOWPTMNUSWQURUHUBMNPWKWNUPUSKMNNQR $.

  $( syl: a derived rule (no PM number). Lean PM.syl, PM/Derived.lean line 20. $)
  ${
    syl.1 $e |- ( a -> b ) $.
    syl.2 $e |- ( b -> c ) $.
    syl $p |- ( a -> c ) $=
      ( wi t2_05 ax-mp )
      ABFZACFZDBCFIJFEABCGHH $.
  $}

  $( kI: a derived rule (no PM number). Lean PM.kI, PM/Derived.lean line 24. $)
  ${
    kI.1 $e |- b $.
    kI $p |- ( a -> b ) $=
      ( wi t2_02 ax-mp )
      BABDCABEF $.
  $}

  $( comm: a derived rule (no PM number). Lean PM.comm, PM/Derived.lean line 27. $)
  ${
    comm.1 $e |- ( a -> ( b -> c ) ) $.
    comm $p |- ( b -> ( a -> c ) ) $=
      ( wi t2_04 ax-mp )
      ABCEEBACEEDABCFG $.
  $}

  $( sylMid: a derived rule (no PM number). Lean PM.sylMid, PM/Derived.lean line 31. $)
  ${
    sylMid.1 $e |- ( a -> ( x0 -> y0 ) ) $.
    sylMid.2 $e |- ( z0 -> x0 ) $.
    sylMid $p |- ( a -> ( z0 -> y0 ) ) $=
      ( wi t2_06 ax-mp syl )
      ABCGZDCGZEDBGKLGFDBCHIJ $.
  $}

  $( sylEnd: a derived rule (no PM number). Lean PM.sylEnd, PM/Derived.lean line 36. $)
  ${
    sylEnd.1 $e |- ( a -> ( x0 -> y0 ) ) $.
    sylEnd.2 $e |- ( y0 -> z0 ) $.
    sylEnd $p |- ( a -> ( x0 -> z0 ) ) $=
      ( wi t2_05 ax-mp syl )
      ABCGZBDGZECDGKLGFBCDHIJ $.
  $}

  $( sylAnt: a derived rule (no PM number). Lean PM.sylAnt, PM/Derived.lean line 41. $)
  ${
    sylAnt.1 $e |- ( a -> b ) $.
    sylAnt $p |- ( ( b -> c ) -> ( a -> c ) ) $=
      ( wi t2_06 ax-mp )
      ABEBCEACEEDABCFG $.
  $}

  $( sylCons: a derived rule (no PM number). Lean PM.sylCons, PM/Derived.lean line 45. $)
  ${
    sylCons.1 $e |- ( b -> c ) $.
    sylCons $p |- ( ( a -> b ) -> ( a -> c ) ) $=
      ( wi t2_05 ax-mp )
      BCEABEACEEDABCFG $.
  $}

  $( andIh: a derived rule (no PM number). Lean PM.andIh, PM/Derived.lean line 49. $)
  ${
    andIh.1 $e |- a $.
    andIh.2 $e |- b $.
    andIh $p |- ( a /\ b ) $=
      ( wa wi t3_2 ax-mp )
      BABEZDABIFCABGHH $.
  $}

  $( andE1h: a derived rule (no PM number). Lean PM.andE1h, PM/Derived.lean line 51. $)
  ${
    andE1h.1 $e |- ( a /\ b ) $.
    andE1h $p |- a $=
      ( wa t3_26 ax-mp )
      ABDACABEF $.
  $}

  $( andE2h: a derived rule (no PM number). Lean PM.andE2h, PM/Derived.lean line 53. $)
  ${
    andE2h.1 $e |- ( a /\ b ) $.
    andE2h $p |- b $=
      ( wa t3_27 ax-mp )
      ABDBCABEF $.
  $}

  $( iffIh: a derived rule (no PM number). Lean PM.iffIh, PM/Derived.lean line 56. $)
  ${
    iffIh.1 $e |- ( a -> b ) $.
    iffIh.2 $e |- ( b -> a ) $.
    iffIh $p |- ( a <-> b ) $=
      ( wi wa wb andIh wn wo df-and cv-refl cv-sym cv-trans df-iff cv-mp )
      ABEZBAEZFZABGZQRCDHSQIRIJIZTQRKZUASTUAUASUALSUAUBMNTSABOMNNP $.
  $}

  $( iffMph: a derived rule (no PM number). Lean PM.iffMph, PM/Derived.lean line 58. $)
  ${
    iffMph.1 $e |- ( a <-> b ) $.
    iffMph $p |- ( a -> b ) $=
      ( wi wb wa df-iff cv-refl cv-trans cv-mp andE1h )
      ABDZBADZABEZLMFZCNOOABGOHIJK $.
  $}

  $( iffMprh: a derived rule (no PM number). Lean PM.iffMprh, PM/Derived.lean line 60. $)
  ${
    iffMprh.1 $e |- ( a <-> b ) $.
    iffMprh $p |- ( b -> a ) $=
      ( wi wb wa df-iff cv-refl cv-trans cv-mp andE2h )
      ABDZBADZABEZLMFZCNOOABGOHIJK $.
  $}

  $( iffSymmh: a derived rule (no PM number). Lean PM.iffSymmh, PM/Derived.lean line 63. $)
  ${
    iffSymmh.1 $e |- ( a <-> b ) $.
    iffSymmh $p |- ( b <-> a ) $=
      ( iffMprh iffMph iffIh )
      BAABCDABCEF $.
  $}

  $( iffTransh: a derived rule (no PM number). Lean PM.iffTransh, PM/Derived.lean line 65. $)
  ${
    iffTransh.1 $e |- ( a <-> b ) $.
    iffTransh.2 $e |- ( b <-> c ) $.
    iffTransh $p |- ( a <-> c ) $=
      ( iffMph syl iffMprh iffIh )
      ACABCABDFBCEFGCBABCEHABDHGI $.
  $}

  $( sylUnder: a derived rule (no PM number). Lean PM.sylUnder, PM/Derived.lean line 68. $)
  ${
    sylUnder.1 $e |- ( h -> ( y0 -> z0 ) ) $.
    sylUnder $p |- ( h -> ( ( x0 -> y0 ) -> ( x0 -> z0 ) ) ) $=
      ( wi t2_05 syl )
      ACDFBCFBDFFEBCDGH $.
  $}

  $( link1: a derived rule (no PM number). Lean PM.link1, PM/Derived.lean line 73. $)
  ${
    link1.1 $e |- ( ( a /\ b ) /\ c ) $.
    link1 $p |- a $=
      ( wa andE1h )
      ABABECDFF $.
  $}

  $( link2: a derived rule (no PM number). Lean PM.link2, PM/Derived.lean line 74. $)
  ${
    link2.1 $e |- ( ( a /\ b ) /\ c ) $.
    link2 $p |- b $=
      ( wa andE1h andE2h )
      ABABECDFG $.
  $}

  $( link3: a derived rule (no PM number). Lean PM.link3, PM/Derived.lean line 75. $)
  ${
    link3.1 $e |- ( ( a /\ b ) /\ c ) $.
    link3 $p |- c $=
      ( wa andE2h )
      ABECDF $.
  $}

  $( iffSylAnt: a derived rule (no PM number). Lean PM.iffSylAnt, PM/Derived.lean line 77. $)
  ${
    iffSylAnt.1 $e |- ( a <-> b ) $.
    iffSylAnt $p |- ( ( a -> c ) <-> ( b -> c ) ) $=
      ( wi iffMprh sylAnt iffMph iffIh )
      ACEBCEBACABDFGABCABDHGI $.
  $}

  $( iffSylCons: a derived rule (no PM number). Lean PM.iffSylCons, PM/Derived.lean line 80. $)
  ${
    iffSylCons.1 $e |- ( a <-> b ) $.
    iffSylCons $p |- ( ( c -> a ) <-> ( c -> b ) ) $=
      ( wi iffMph sylCons iffMprh iffIh )
      CAECBECABABDFGCBAABDHGI $.
  $}

  $( pm2_73: PM *2.73, Vol. I (1910) p. 113. Lean PM.pm2_73, PM/Derived.lean line 86. $)
  pm2_73 $p |- ( ( p -> q ) -> ( ( ( p \/ q ) \/ r ) -> ( q \/ r ) ) ) $=
    ( wi wo t2_621 t2_38 syl )
    ABDABEZBDICEBCEDABFCIBGH $.

  $( pm2_74: PM *2.74, Vol. I (1910) p. 113. Lean PM.pm2_74, PM/Derived.lean line 89. $)
  pm2_74 $p |- ( ( q -> p ) -> ( ( ( p \/ q ) \/ r ) -> ( p \/ r ) ) ) $=
    ( wi wo pm2_73 ax-perm t2_38 ax-mp sylMid )
    BADBAEZCEZACEABEZCEZBACFMKDNLDABGCMKHIJ $.

  $( pm2_75: PM *2.75, Vol. I (1910) p. 113. Lean PM.pm2_75, PM/Derived.lean line 93. $)
  pm2_75 $p |- ( ( p \/ q ) -> ( ( p \/ ( q -> r ) ) -> ( p \/ r ) ) ) $=
    ( wo wn wi ax-perm t2_53 syl pm2_74 t2_31 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp
    sylMid )
    ABDZABEZDCDZACDZABCFZDZTUAAFZUBUCFTBADUFABGBAHIAUACJIAUACDZDZUBFZUEUBFZAUACKUIUHEZUBDZUJUHUBLULU
    EEZUBDZUJUKUMUBUBUHUEAAUGUDAMUGUGUDUGMUDUGBCLNOPQUBMPUJUNUEUBLNOORS $.

  $( pm2_76: PM *2.76, Vol. I (1910) p. 113. Lean PM.pm2_76, PM/Derived.lean line 97. $)
  pm2_76 $p |- ( ( p \/ ( q -> r ) ) -> ( ( p \/ q ) -> ( p \/ r ) ) ) $=
    ( wo wi pm2_75 comm )
    ABDABCEDACDABCFG $.

  $( pm2_77: PM *2.77, Vol. I (1910) p. 113. Lean PM.pm2_77, PM/Derived.lean line 100. $)
  pm2_77 $p |- ( ( p -> ( q -> r ) ) -> ( ( p -> q ) -> ( p -> r ) ) ) $=
    ( wn wi wo pm2_76 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ADZBCEZFZOBFZOCFZEZEZAPEZABEZACEZEZEZOBCGUAQDZTFZUFQTHUHUBDZUEFZUFUGUITUEQUBQQUBQIUBQAPHJKLTRDZS
    FZUERSHULUCDZUDFZUEUKUMSUDRUCRRUCRIUCRABHJKLSSUDSIUDSACHJKMUEUNUCUDHJKKMUFUJUBUEHJKKN $.

  $( ofPf: a derived rule (no PM number). Lean PM.ofPf, PM/Derived.lean line 256. $)
  ${
    ofPf.1 $e |- ph0 $.
    ofPf $p |- ph0 $=
      ( )
      B $.
  $}

  $( t2_64: PM *2.64, Vol. I (1910) p. 112. Lean PM.t2_64, PM/Replay2.lean line 25. $)
  t2_64 $p |- ( ( p \/ q ) -> ( ( p \/ -. q ) -> p ) ) $=
    ( wo wn wi ax-perm t2_63 sylMid syl )
    ABCBACZABDZCZAEABFJKACALBAGAKFHI $.

  $( t2_65: PM *2.65, Vol. I (1910) p. 112. Lean PM.t2_65, PM/Replay2.lean line 29. $)
  t2_65 $p |- ( ( p -> q ) -> ( ( p -> -. q ) -> -. p ) ) $=
    ( wn wo wi t2_64 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ACZBDZNBCZDZNEZEZABEZAPEZNEZEZNBFSOCZRDZUCORGUETCZUBDZUCUDUFRUBOTOOTOHTOABGIJKRQCZNDZUBQNGUIUACZ
    NDZUBUHUJNNQUAQQUAQHUAQAPGIJKNHLUBUKUANGIJJLUCUGTUBGIJJM $.

  $( t2_69: PM *2.69, Vol. I (1910) p. 113. Lean PM.t2_69, PM/Replay2.lean line 32. $)
  t2_69 $p |- ( ( ( p -> q ) -> q ) -> ( ( q -> p ) -> p ) ) $=
    ( wi wo t2_68 ax-perm syl t2_62 )
    ABCBCZBADZBACACIABDJABEABFGBAHG $.

  $( t2_73: PM *2.73, Vol. I (1910) p. 113. Lean PM.t2_73, PM/Replay2.lean line 36. $)
  t2_73 $p |- ( ( p -> q ) -> ( ( ( p \/ q ) \/ r ) -> ( q \/ r ) ) ) $=
    ( wi wo t2_621 t2_38 syl )
    ABDABEZBDICEBCEDABFCIBGH $.

  $( t2_74: PM *2.74, Vol. I (1910) p. 113. Lean PM.t2_74, PM/Replay2.lean line 45. $)
  t2_74 $p |- ( ( q -> p ) -> ( ( ( p \/ q ) \/ r ) -> ( p \/ r ) ) ) $=
    ( wi wo t2_73 t2_32 ax-assoc syl t2_31 sylMid )
    BADBAECEZACEZABECEZBACFNBMEZLNABCEEOABCGABCHIBACJIK $.

  $( t2_75: PM *2.75, Vol. I (1910) p. 113. Lean PM.t2_75, PM/Replay2.lean line 58. $)
  t2_75 $p |- ( ( p \/ q ) -> ( ( p \/ ( q -> r ) ) -> ( p \/ r ) ) ) $=
    ( wo wn wi ax-perm t2_53 syl t2_74 t2_31 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp
    sylMid )
    ABDZABEZDCDZACDZABCFZDZTUAAFZUBUCFTBADUFABGBAHIAUACJIAUACDZDZUBFZUEUBFZAUACKUIUHEZUBDZUJUHUBLULU
    EEZUBDZUJUKUMUBUBUHUEAAUGUDAMUGUGUDUGMUDUGBCLNOPQUBMPUJUNUEUBLNOORS $.

  $( t2_76: PM *2.76, Vol. I (1910) p. 113. Lean PM.t2_76, PM/Replay2.lean line 69. $)
  t2_76 $p |- ( ( p \/ ( q -> r ) ) -> ( ( p \/ q ) -> ( p \/ r ) ) ) $=
    ( wo wi t2_75 t2_04 ax-mp )
    ABDZABCEDZACDZEEJIKEEABCFIJKGH $.

  $( t2_77: PM *2.77, Vol. I (1910) p. 113. Lean PM.t2_77, PM/Replay2.lean line 73. $)
  t2_77 $p |- ( ( p -> ( q -> r ) ) -> ( ( p -> q ) -> ( p -> r ) ) ) $=
    ( wn wi wo t2_76 df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp )
    ADZBCEZFZOBFZOCFZEZEZAPEZABEZACEZEZEZOBCGUAQDZTFZUFQTHUHUBDZUEFZUFUGUITUEQUBQQUBQIUBQAPHJKLTRDZS
    FZUERSHULUCDZUDFZUEUKUMSUDRUCRRUCRIUCRABHJKLSSUDSIUDSACHJKMUEUNUCUDHJKKMUFUJUBUEHJKKN $.

  $( t2_81: PM *2.81, Vol. I (1910) p. 113. Lean PM.t2_81, PM/Replay2.lean line 76. $)
  t2_81 $p |- ( ( q -> ( r -> s ) ) -> ( ( p \/ q ) -> ( ( p \/ r ) -> ( p \/ s ) ) ) ) $=
    ( wi wo ax-sum t2_76 t2_05 ax-mp syl )
    BCDEZEABFZALFZEZMACFADFEZEZABLGNPEOQEACDHMNPIJK $.

  $( t2_82: PM *2.82, Vol. I (1910) p. 113. Lean PM.t2_82, PM/Replay2.lean line 88. $)
  t2_82 $p |- ( ( ( p \/ q ) \/ r ) -> ( ( ( p \/ -. r ) \/ s ) -> ( ( p \/ q ) \/ s ) ) ) $=
    ( wo wn wi t2_32 t2_8 t2_81 ax-mp t2_31 sylEnd sylMid syl )
    ABEZCEABCEZEZACFZEDEZPDEZGABCHRASDEZEZUATRUCABDEZEZUAQUBUDGGRUCUEGGBCDIAQUBUDJKABDLMASDHNO $.

  $( t2_83: PM *2.83, Vol. I (1910) p. 113. Lean PM.t2_83, PM/Replay2.lean line 98. $)
  t2_83 $p |- ( ( p -> ( q -> r ) ) -> ( ( p -> ( r -> s ) ) -> ( p -> ( q -> s ) ) ) ) $=
    ( wi wn wo t2_31 df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp t2_82 t2_32 sylEnd sylMid
    syl )
    ABCEZEZAFZBFZGZCGZACDEZEZABDEZEZEUCUDCGZGZUFEZUBUFEZUCUDCHUMULFZUFGZUNULUFIUPUBFZUFGZUNUOUQUFUFU
    LUBULUCUAGZUBUCUCUKUAUCJZUKUKUAUKJUAUKBCIKLMUBUSAUAIKLNUFJMUNURUBUFIKLLOUFUCCFZGDGZUJUHUFVBUEDGZ
    UJUCUDCDPVCUCUDDGZGZEZVCUJEZUCUDDQVFVCFZVEGZVGVCVEIVIVHUJGZVGVHVHVEUJVHJVEUCUIGZUJUCUCVDUIUTVDVD
    UIVDJUIVDBDIKLMUJVKAUIIKLMVGVJVCUJIKLLORUCVADGZGZVBEZUHVBEZUCVADHVNVMFZVBGZVOVMVBIVQUHFZVBGZVOVP
    VRVBVBVMUHVMUCUGGZUHUCUCVLUGUTVLVLUGVLJUGVLCDIKLMUHVTAUGIKLNVBJMVOVSUHVBIKLLOST $.

  $( t3_3: PM *3.3, Vol. I (1910) p. 117. Lean PM.t3_3, PM/Replay2.lean line 107. $)
  t3_3 $p |- ( ( ( p /\ q ) -> r ) -> ( p -> ( q -> r ) ) ) $=
    ( wa wi wn wo t2_08 df-imp cv-refl df-and cv-trans cv-neg cv-or cv-sym cv-mp t2_15 syl t2_04
    t2_17 t2_05 ax-mp )
    ABDZCEZACFZBFZEZEZABCEZEZUDUEAUFEZEZUHUDUEAFUFGZEZULUDUMFZCEZUNUDUDEZUDUPEZUDHUQUDFZUDGZURUDUDIU
    TUSUPGZURUSUSUDUPUSJUDUCFZCGZUPUCCIVCUOFZCGZUPVBVDCCUCUOUCUOUOABKUOJLMCJNUPVEUOCIOLLNURVAUDUPIOL
    LPUMCQRUNUNEZUNULEZUNHVFUNFZUNGZVGUNUNIVIVHULGZVGVHVHUNULVHJUNUEFZUMGZULUEUMIVLVKUKGZULVKVKUMUKV
    KJUMUMUKUMJUKUMAUFIOLNULVMUEUKIOLLNVGVJUNULIOLLPRUEAUFSRUGUIEUHUJEBCTAUGUIUAUBR $.

  $( t3_37: PM *3.37, Vol. I (1910) p. 118. Lean PM.t3_37, PM/Replay2.lean line 124. $)
  t3_37 $p |- ( ( ( p /\ q ) -> r ) -> ( ( p /\ -. r ) -> -. q ) ) $=
    ( wa wi wn t3_3 t2_16 t2_05 ax-mp syl t3_31 )
    ABDCEZACFZBFZEZEZANDOEMABCEZEZQABCGRPESQEBCHARPIJKANOLK $.

  $( t3_43: PM *3.43, Vol. I (1910) p. 118. Lean PM.t3_43, PM/Replay2.lean line 138. $)
  t3_43 $p |- ( ( ( p -> q ) /\ ( p -> r ) ) -> ( p -> ( q /\ r ) ) ) $=
    ( wi wa t3_2 t2_05 ax-mp t2_77 syl t3_31 )
    ABDZACDZABCEZDZDZDLMEODLACNDZDZPBQDLRDBCFABQGHACNIJLMOKH $.

  $( t3_44: PM *3.44, Vol. I (1910) p. 118. Lean PM.t3_44, PM/Replay2.lean line 149. $)
  t3_44 $p |- ( ( ( q -> p ) /\ ( r -> p ) ) -> ( ( q \/ r ) -> p ) ) $=
    ( wi wa wn wo t3_33 t2_6 syl t3_3 ax-mp t2_04 t3_31 t2_53 sylMid )
    BADZCADZEZBFZCDZABCGUASADZDSUAADDUAQRADDZUBUARQADZDZUCUAREZUDDUAUEDUFTADUDTCAHBAIJUARUDKLRQAMJQR
    ANJUASAMLBCOP $.

  $( t3_47: PM *3.47, Vol. I (1910) p. 119. Lean PM.t3_47, PM/Replay2.lean line 167. $)
  t3_47 $p |- ( ( ( p -> r ) /\ ( q -> s ) ) -> ( ( p /\ q ) -> ( r /\ s ) ) ) $=
    ( wi wa t3_27 t3_45 syl t3_22 sylEnd t3_26 t2_83 ax-mp )
    ACEZBDEZFZBCFZCDFZEEZQABFZSEEZQRDCFZSQPRUCEOPGBDCHIDCJKQUAREETUBEQUACBFZRQOUAUDEOPLACBHICBJKQUAR
    SMNN $.

  $( t3_48: PM *3.48, Vol. I (1910) p. 119. Lean PM.t3_48, PM/Replay2.lean line 187. $)
  t3_48 $p |- ( ( ( p -> r ) /\ ( q -> s ) ) -> ( ( p \/ q ) -> ( r \/ s ) ) ) $=
    ( wi wa wo t3_27 ax-sum syl ax-perm sylMid t3_26 t2_83 ax-mp )
    ACEZBDEZFZBCGZCDGZEEZRABGZTEEZRCBGZTSRQUDTEPQHCBDIJBCKLRUBSEEUAUCERBAGZSUBRPUESEPQMBACIJABKLRUBS
    TNOO $.

  $( t4_11: PM *4.11, Vol. I (1910) p. 122. Lean PM.t4_11, PM/Replay2.lean line 204. $)
  t4_11 $p |- ( ( p <-> q ) <-> ( -. p <-> -. q ) ) $=
    ( wb wn wi wa t2_16 andIh t3_47 wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-neg cv-or
    cv-mp ax-mp t3_22 syl t2_17 iffIh )
    ABCZADZBDZCZUEUGUFEZUFUGEZFZUHABEZUIEZBAEZUJEZFZUEUKEZUMUOABGBAGHUPULUNFZUKEZEZUPUQEZULUNUIUJIUT
    UPDZUSJZVAUPUSKVCVBUQJZVAVBVBUSUQVBLUSURDZUKJZUQURUKKVFUEDZUKJZUQVEVGUKUKURUEURULDUNDJDZUEULUNMZ
    VIURUEVIVIURVILURVIVJNOUEURABPNOOZQUKLRUQVHUEUKKNOORVAVDUPUQKNOOSTUKUJUIFZEZUKUHEZUIUJUAVMUKDZVL
    JZVNUKVLKVPVOUHJZVNVOVOVLUHVOLVLUJDUIDJDZUHUJUIMZVRVLUHVRVRVLVRLVLVRVSNOUHVLUFUGPNOOZRVNVQUKUHKN
    OOSUBUHUNULFZUEUJUNEZUIULEZFZUHWAEZWBWCBAUCABUCHWDVLWAEZEZWDWEEZUJUIUNULIWGWDDZWFJZWHWDWFKWJWIWE
    JZWHWIWIWFWEWILWFVLDZWAJZWEVLWAKWMUHDZWAJZWEWLWNWAWAVLUHVTQWALRWEWOUHWAKNOORWHWKWDWEKNOOSTWAUREZ
    WAUEEZUNULUAWPWADZURJZWQWAURKWSWRUEJZWQWRWRURUEWRLVKRWQWTWAUEKNOOSUBUD $.

  $( t4_12: PM *4.12, Vol. I (1910) p. 122. Lean PM.t4_12, PM/Replay2.lean line 228. $)
  t4_12 $p |- ( ( p <-> -. q ) <-> ( q <-> -. p ) ) $=
    ( wn wb wi wa t2_03 t2_15 andIh t3_47 wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-neg
    cv-or cv-mp ax-mp iffIh )
    ABCZDZBACZDZAUCEZBUEEZEZUCAEZUEBEZEZFZUDUFEZUIULABGBAHIUMUGUJFZUHUKFZEZEZUMUNEZUGUJUHUKJURUMCZUQ
    KZUSUMUQLVAUTUNKZUSUTUTUQUNUTMUQUOCZUPKZUNUOUPLVDUDCZUFKZUNVCVEUPUFUOUDUOUGCUJCKCZUDUGUJNZVGUOUD
    VGVGUOVGMUOVGVHOPUDUOAUCQOPPZRUPUHCUKCKCZUFUHUKNZVJUPUFVJVJUPVJMUPVJVKOPUFUPBUEQOPPZSUNVFUDUFLOP
    PSUSVBUMUNLOPPTUAUHUGEZUKUJEZFZUFUDEZVMVNBAGABHIVOUPUOEZEZVOVPEZUHUKUGUJJVRVOCZVQKZVSVOVQLWAVTVP
    KZVSVTVTVQVPVTMVQUPCZUOKZVPUPUOLWDUFCZUDKZVPWCWEUOUDUPUFVLRVISVPWFUFUDLOPPSVSWBVOVPLOPPTUAUB $.

  $( t4_14: PM *4.14, Vol. I (1910) p. 122. Lean PM.t4_14, PM/Replay2.lean line 244. $)
  t4_14 $p |- ( ( ( p /\ q ) -> r ) <-> ( ( p /\ -. r ) -> -. q ) ) $=
    ( wa wi wn t3_37 t4_13 iffMprh sylEnd sylCons t2_16 wo df-imp cv-refl cv-trans cv-neg df-and
    cv-sym cv-or cv-mp ax-mp sylMid iffIh )
    ABDZCEACFZDBFZEZABCGUHAUGFZDZCUEUHUJUFFZCAUFUGGCUKCHIJAUIFZEZAUGEZEZUEUJEZAULUGUGULUGHIKUOUNFZUM
    FZEZEZUOUPEZUMUNLUTUOFZUSMZVAUOUSNVCVBUPMZVAVBVBUSUPVBOUSUQFZURMZUPUQURNVFUEFZUJMZUPVEVGURUJUQUE
    UQAFZUGMZFZUEUNVJUNVJVJAUGNVJOPQUEVKABRSPQURVIULMZFZUJUMVLUMVLVLAULNVLOPQUJVMAUIRSPTUPVHUEUJNSPP
    TVAVDUOUPNSPPUAUBUCUD $.

  $( t4_15: PM *4.15, Vol. I (1910) p. 122. Lean PM.t4_15, PM/Replay2.lean line 263. $)
  t4_15 $p |- ( ( ( p /\ q ) -> -. r ) <-> ( ( q /\ r ) -> -. p ) ) $=
    ( wa wn wi t3_22 iffIh iffSylAnt t4_14 iffTransh wb t4_13 iffSymmh iffSylCons t4_11 df-iff wo
    df-and df-imp cv-refl cv-trans cv-neg cv-sym cv-or cv-mp iffMph ax-mp )
    ABDZCEZFZBUJEZDZAEZFZBCDZUNFUKBADZUJFUOUIUQUJUIUQABGBAGHIBAUJJKUMUPUNBULEZFZBUJFZLZUMUPLZURUJBUJ
    URUJMNOVAVBVAUSEZUTEZLZLZVAVBLZUSUTPVFVAVEFZVEVAFZDZVGVAVEQVJVHEZVIEZRZEZVGVHVISVNVAVBFZVBVAFZDZ
    VGVNVOEZVPEZRZEZVQVMVTVKVRVLVSVHVOVHVAEZVERZVOVAVETWCWBVBRZVOWBWBVEVBWBUAVEVCVDFZVDVCFZDZVBVCVDQ
    WGWEEZWFEZRZEZVBWEWFSWKUMUPFZUPUMFZDZVBWKWLEZWMEZRZEZWNWJWQWHWOWIWPWEWLWEVCEZVDRZWLVCVDTWTUMEZUP
    RZWLWSXAVDUPVCUMVCBEZURRZEZUMUSXDUSXDXDBURTXDUAUBUCUMXEBULSUDUBZUCVDXCUJRZEZUPUTXGUTXGXGBUJTXGUA
    UBUCUPXHBCSUDUBZUEWLXBUMUPTUDUBUBUCWFWMWFVDEZVCRZWMVDVCTXKUPEZUMRZWMXJXLVCUMVDUPXIUCXFUEWMXMUPUM
    TUDUBUBUCUEUCWNWRWLWMSUDUBVBWNUMUPQUDUBUBUBZUEVOWDVAVBTUDUBUBUCVIVPVIVEEZVARZVPVEVATXPVBEZVARZVP
    XOXQVAVAVEVBXNUCVAUAUEVPXRVBVATUDUBUBUCUEUCVQWAVOVPSUDUBVGVQVAVBQUDUBUBUBUFUGUHIK $.

  $( t4_22: PM *4.22, Vol. I (1910) p. 122. Lean PM.t4_22, PM/Replay2.lean line 277. $)
  t4_22 $p |- ( ( ( p <-> q ) /\ ( q <-> r ) ) -> ( p <-> r ) ) $=
    ( wb wa wi t3_27 t3_26 wn wo df-imp df-and cv-refl cv-sym cv-trans df-iff cv-neg cv-or cv-mp
    syl t2_83 ax-mp andIh t3_43 )
    ABDZBCDZEZACFZFZUGCAFZFZEZUGACDZFZUIUKUGBCFZFZUIUGUFUOUEUFGZUOCBFZEZUOFZUFUOFZUOURHUTUSIZUOJZVAU
    SUOKVCUFIZUOJZVAVBVDUOUOUSUFUSUOIURIJIZUFUOURLZVFUSUFVFVFUSVFMUSVFVGNOUFUSBCPNOOQZUOMRVAVEUFUOKN
    OOSTUGABFZFUPUIFUGUEVIUEUFHZVIBAFZEZVIFZUEVIFZVIVKHVMVLIZVIJZVNVLVIKVPUEIZVIJZVNVOVQVIVIVLUEVLVI
    IVKIJIZUEVIVKLZVSVLUEVSVSVLVSMVLVSVTNOUEVLABPNOOQZVIMRVNVRUEVIKNOOSTUGABCUAUBUBUGVKFZUKUGUEVKVJV
    LVKFZUEVKFZVIVKGWCVOVKJZWDVLVKKWEVQVKJZWDVOVQVKVKWAVKMRWDWFUEVKKNOOSTUGURFWBUKFUGUFURUQUSURFZUFU
    RFZUOURGWGVBURJZWHUSURKWIVDURJZWHVBVDURURVHURMRWHWJUFURKNOOSTUGCBAUAUBUBUCULUGUHUJEZFZFZULUNFZUG
    UHUJUDWMULIZWLJZWNULWLKWPWOUNJZWNWOWOWLUNWOMWLUGIZWKJZUNUGWKKWSWRUMJZUNWRWRWKUMWRMWKUHIUJIJIZUMU
    HUJLZXAWKUMXAXAWKXAMWKXAXBNOUMWKACPNOORUNWTUGUMKNOORWNWQULUNKNOOSUB $.

  $( t4_32: PM *4.32, Vol. I (1910) p. 123. Lean PM.t4_32, PM/Replay2.lean line 306. $)
  t4_32 $p |- ( ( ( p /\ q ) /\ r ) <-> ( p /\ ( q /\ r ) ) ) $=
    ( wa wn wi wb t4_15 t2_03 iffIh iffTransh t4_11 df-iff wo df-and df-imp cv-refl cv-trans cv-neg
    cv-sym cv-or cv-mp iffMph ax-mp )
    ABDZCEZFZABCDZEZFZGZUECDZAUHDZGZUGUHAEZFZUJABCHUPUJUHAIAUHIJKUKUNUKUGEZUJEZGZGZUKUNGZUGUJLUTUKUS
    FZUSUKFZDZVAUKUSMVDVBEZVCEZNZEZVAVBVCOVHUKUNFZUNUKFZDZVAVHVIEZVJEZNZEZVKVGVNVEVLVFVMVBVIVBUKEZUS
    NZVIUKUSPVQVPUNNZVIVPVPUSUNVPQUSUQURFZURUQFZDZUNUQURMWAVSEZVTEZNZEZUNVSVTOWEULUMFZUMULFZDZUNWEWF
    EZWGEZNZEZWHWDWKWBWIWCWJVSWFVSUQEZURNZWFUQURPWNULEZUMNZWFWMWOURUMUQULUQUEEUFNZEZULUGWQUGWQWQUEUF
    PWQQRSULWRUECOTRZSURUOUINZEZUMUJWTUJWTWTAUIPWTQRSUMXAAUHOTRZUAWFWPULUMPTRRSVTWGVTUREZUQNZWGURUQP
    XDUMEZULNZWGXCXEUQULURUMXBSWSUAWGXFUMULPTRRSUASWHWLWFWGOTRUNWHULUMMTRRRZUAVIVRUKUNPTRRSVCVJVCUSE
    ZUKNZVJUSUKPXIUNEZUKNZVJXHXJUKUKUSUNXGSUKQUAVJXKUNUKPTRRSUASVKVOVIVJOTRVAVKUKUNMTRRRUBUCUD $.

  $( t4_36: PM *4.36, Vol. I (1910) p. 124. Lean PM.t4_36, PM/Replay2.lean line 318. $)
  t4_36 $p |- ( ( p <-> q ) -> ( ( p /\ r ) <-> ( q /\ r ) ) ) $=
    ( wi wa wb t3_45 andIh t3_47 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-neg cv-or
    cv-mp ax-mp )
    ABDZACEZBCEZDZDZBADZUDUCDZDZEZABFZUCUDFZDZUFUIABCGBACGHUJUBUGEZUEUHEZDZDZUJUMDZUBUGUEUHIUQUJJZUP
    KZURUJUPLUTUSUMKZURUSUSUPUMUSMUPUNJZUOKZUMUNUOLVCUKJZULKZUMVBVDUOULUNUKUNUBJUGJKJZUKUBUGNZVFUNUK
    VFVFUNVFMUNVFVGOPUKUNABQOPPRUOUEJUHJKJZULUEUHNZVHUOULVHVHUOVHMUOVHVIOPULUOUCUDQOPPSUMVEUKULLOPPS
    URVAUJUMLOPPTUA $.

  $( t4_37: PM *4.37, Vol. I (1910) p. 124. Lean PM.t4_37, PM/Replay2.lean line 328. $)
  t4_37 $p |- ( ( p <-> q ) -> ( ( p \/ r ) <-> ( q \/ r ) ) ) $=
    ( wi wo wa wb ax-sum ax-perm sylMid sylEnd andIh t3_47 wn df-imp cv-refl df-and cv-sym cv-trans
    df-iff cv-neg cv-or cv-mp ax-mp )
    ABDZACEZBCEZDZDZBADZUGUFDZDZFZABGZUFUGGZDZUIULUEUFCBEZUGUECAEZUQUFCABHACIJCBIKUJUGURUFUJUQURUGCB
    AHBCIJCAIKLUMUEUJFZUHUKFZDZDZUMUPDZUEUJUHUKMVBUMNZVAEZVCUMVAOVEVDUPEZVCVDVDVAUPVDPVAUSNZUTEZUPUS
    UTOVHUNNZUOEZUPVGVIUTUOUSUNUSUENUJNENZUNUEUJQZVKUSUNVKVKUSVKPUSVKVLRSUNUSABTRSSUAUTUHNUKNENZUOUH
    UKQZVMUTUOVMVMUTVMPUTVMVNRSUOUTUFUGTRSSUBUPVJUNUOORSSUBVCVFUMUPORSSUCUD $.

  $( t4_38: PM *4.38, Vol. I (1910) p. 124. Lean PM.t4_38, PM/Replay2.lean line 344. $)
  t4_38 $p |- ( ( ( p <-> r ) /\ ( q <-> s ) ) -> ( ( p /\ q ) <-> ( r /\ s ) ) ) $=
    ( wb wa wi t4_32 df-iff wn wo df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp iffMph
    t2_08 iffMprh t3_22 andIh t3_47 ax-mp syl )
    ACEZBDEZFZACGZBDGZFZCAGZDBGZFZFZABFZCDFZEZUJUKULUPFZFZUQUJUKUNULUOFZFZFZVBUJVEUKUNFZVCFZVEEZUJVE
    EZUKUNVCHVHVGVEGZVEVGGZFZVIVGVEIVLVJJZVKJZKZJZVIVJVKLVPUJVEGZVEUJGZFZVIVPVQJZVRJZKZJZVSVOWBVMVTV
    NWAVJVQVJVGJZVEKZVQVGVEMWEUJJZVEKZVQWDWFVEVEVGUJVGVFJZVCJZKZJZUJVFVCLWKUHJZUIJZKZJZUJWJWNWHWLWIW
    MVFUHVFUKJUNJKJZUHUKUNLZWPVFUHWPWPVFWPNVFWPWQOPUHVFACIOPPQVCUIVCULJUOJKJZUIULUOLZWRVCUIWRWRVCWRN
    VCWRWSOPUIVCBDIOPPQRQUJWOUHUILOPPZQVENRVQWGUJVEMOPPQVKVRVKVEJZVGKZVRVEVGMXBXAUJKZVRXAXAVGUJXANWT
    RVRXCVEUJMOPPQRQVSWCVQVRLOPVIVSUJVEIOPPPSTUKUKGZVDVAGZFVEVBGXDXEUKUAVDULUNFZUOFZVAVDUNULFZUOFZXG
    XIVDUNULUOHUBXHXFGZUOUOGZFXIXGGXJXKUNULUCUOUAUDXHUOXFUOUEUFUGXGVAULUNUOHTUGUDUKVDUKVAUEUFUGUQVBU
    KULUPHUBUGUMURUSGZGZUPUSURGZGZFZUQUTGZXMXOABCDUECDABUEUDXPUQXLXNFZGZGZXPXQGZUMUPXLXNUEXTXPJZXSKZ
    YAXPXSMYCYBXQKZYAYBYBXSXQYBNXSUQJZXRKZXQUQXRMYFYEUTKZXQYEYEXRUTYENXRXLJXNJKJZUTXLXNLZYHXRUTYHYHX
    RYHNXRYHYIOPUTXRURUSIOPPRXQYGUQUTMOPPRYAYDXPXQMOPPSUFUG $.

  $( t4_39: PM *4.39, Vol. I (1910) p. 124. Lean PM.t4_39, PM/Replay2.lean line 376. $)
  t4_39 $p |- ( ( ( p <-> r ) /\ ( q <-> s ) ) -> ( ( p \/ q ) <-> ( r \/ s ) ) ) $=
    ( wb wa wi wo t4_32 df-iff wn df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp iffMph
    t2_08 iffMprh t3_22 andIh t3_47 ax-mp syl t3_48 )
    ACEZBDEZFZACGZBDGZFZCAGZDBGZFZFZABHZCDHZEZUKULUMUQFZFZURUKULUOUMUPFZFZFZVCUKVFULUOFZVDFZVFEZUKVF
    EZULUOVDIVIVHVFGZVFVHGZFZVJVHVFJVMVKKZVLKZHZKZVJVKVLLVQUKVFGZVFUKGZFZVJVQVRKZVSKZHZKZVTVPWCVNWAV
    OWBVKVRVKVHKZVFHZVRVHVFMWFUKKZVFHZVRWEWGVFVFVHUKVHVGKZVDKZHZKZUKVGVDLWLUIKZUJKZHZKZUKWKWOWIWMWJW
    NVGUIVGULKUOKHKZUIULUOLZWQVGUIWQWQVGWQNVGWQWROPUIVGACJOPPQVDUJVDUMKUPKHKZUJUMUPLZWSVDUJWSWSVDWSN
    VDWSWTOPUJVDBDJOPPQRQUKWPUIUJLOPPZQVFNRVRWHUKVFMOPPQVLVSVLVFKZVHHZVSVFVHMXCXBUKHZVSXBXBVHUKXBNXA
    RVSXDVFUKMOPPQRQVTWDVRVSLOPVJVTUKVFJOPPPSTULULGZVEVBGZFVFVCGXEXFULUAVEUMUOFZUPFZVBVEUOUMFZUPFZXH
    XJVEUOUMUPIUBXIXGGZUPUPGZFXJXHGXKXLUOUMUCUPUAUDXIUPXGUPUEUFUGXHVBUMUOUPITUGUDULVEULVBUEUFUGURVCU
    LUMUQIUBUGUNUSUTGZGZUQUTUSGZGZFZURVAGZXNXPABCDUHCDABUHUDXQURXMXOFZGZGZXQXRGZUNUQXMXOUEYAXQKZXTHZ
    YBXQXTMYDYCXRHZYBYCYCXTXRYCNXTURKZXSHZXRURXSMYGYFVAHZXRYFYFXSVAYFNXSXMKXOKHKZVAXMXOLZYIXSVAYIYIX
    SYINXSYIYJOPVAXSUSUTJOPPRXRYHURVAMOPPRYBYEXQXRMOPPSUFUG $.

  $( t4_4: PM *4.4, Vol. I (1910) p. 124. Lean PM.t4_4, PM/Replay2.lean line 407. $)
  t4_4 $p |- ( ( p /\ ( q \/ r ) ) <-> ( ( p /\ q ) \/ ( p /\ r ) ) ) $=
    ( wo wa wi t3_2 andIh t3_43 ax-mp t3_48 syl t3_31 t3_26 t3_44 t3_27 iffIh )
    ABCDZEZABEZACEZDZARUBFZFSUBFABTFZCUAFZEZUCAUDFZAUEFZEAUFFUGUHABGACGHAUDUEIJBCTUAKLARUBMJUBAFZUBR
    FZEUBSFUIUJTAFZUAAFZEUIUKULABNACNHATUAOJTBFZUACFZEUJUMUNABPACPHTUABCKJHUBARIJQ $.

  $( t4_41: PM *4.41, Vol. I (1910) p. 124. Lean PM.t4_41, PM/Replay2.lean line 436. $)
  t4_41 $p |- ( ( p \/ ( q /\ r ) ) <-> ( ( p \/ q ) /\ ( p \/ r ) ) ) $=
    ( wa wo wi t3_26 ax-sum ax-mp t3_27 andIh t3_43 wn t2_53 t3_47 syl t2_54 iffIh )
    ABCDZEZABEZACEZDZTUAFZTUBFZDTUCFUDUESBFUDBCGASBHISCFUEBCJASCHIKTUAUBLIUCAMZSFZTUCUFBFZUFCFZDZUGU
    AUHFZUBUIFZDUCUJFUKULABNACNKUAUBUHUIOIUFBCLPASQPR $.

  $( t4_42: PM *4.42, Vol. I (1910) p. 124. Lean PM.t4_42, PM/Replay2.lean line 457. $)
  t4_42 $p |- ( p <-> ( ( p /\ q ) \/ ( p /\ -. q ) ) ) $=
    ( wn wo wa wi t2_11 t3_21 ax-mp t3_26 iffIh t4_4 iffTransh )
    AABBCZDZEZABEANEDAPOAPFBGAOHIAOJKABNLM $.

  $( t4_43: PM *4.43, Vol. I (1910) p. 125. Lean PM.t4_43, PM/Replay2.lean line 472. $)
  t4_43 $p |- ( p <-> ( ( p \/ q ) /\ ( p \/ -. q ) ) ) $=
    ( wo wn wa wi t2_2 andIh t3_43 ax-mp t2_53 t3_47 t2_65 t2_14 sylEnd t3_31 syl iffIh )
    AABCZABDZCZEZASFZAUAFZEAUBFUCUDABGATGHASUAIJUBADZBFZUETFZEZASUFFZUAUGFZEUBUHFUIUJABKATKHSUAUFUGL
    JUFUGAFFUHAFUFUGUEDAUEBMANOUFUGAPJQR $.

  $( t4_44: PM *4.44, Vol. I (1910) p. 125. Lean PM.t4_44, PM/Replay2.lean line 493. $)
  t4_44 $p |- ( p <-> ( p \/ ( p /\ q ) ) ) $=
    ( wa wo t2_2 wi t2_08 t3_26 andIh t3_44 ax-mp iffIh )
    AAABCZDZAMEAAFZMAFZCNAFOPAGABHIAAMJKL $.

  $( t4_45: PM *4.45, Vol. I (1910) p. 125. Lean PM.t4_45, PM/Replay2.lean line 505. $)
  t4_45 $p |- ( p <-> ( p /\ ( p \/ q ) ) ) $=
    ( wo wa wi t2_08 t2_2 andIh t3_43 ax-mp t3_26 iffIh )
    AAABCZDZAAEZAMEZDANEOPAFABGHAAMIJAMKL $.

  $( t4_52: PM *4.52, Vol. I (1910) p. 125. Lean PM.t4_52, PM/Replay2.lean line 516. $)
  t4_52 $p |- ( ( p /\ -. q ) <-> -. ( -. p \/ q ) ) $=
    ( wn wa wo t4_5 wi wb t4_13 iffSymmh iffSylCons t4_11 df-iff df-and df-imp cv-refl cv-trans
    cv-neg cv-or cv-sym cv-mp iffMph ax-mp iffTransh )
    ABCZDACZUECZEZCZUFBEZCZAUEFAUGGZABGZHZUIUKHZUGBABUGBIJKUNUOUNULCZUMCZHZHZUNUOHZULUMLUSUNURGZURUN
    GZDZUTUNURMVCVACZVBCZEZCZUTVAVBNVGUNUOGZUOUNGZDZUTVGVHCZVICZEZCZVJVFVMVDVKVEVLVAVHVAUNCZUREZVHUN
    UROVPVOUOEZVHVOVOURUOVOPURUPUQGZUQUPGZDZUOUPUQMVTVRCZVSCZEZCZUOVRVSNWDUIUKGZUKUIGZDZUOWDWECZWFCZ
    EZCZWGWCWJWAWHWBWIVRWEVRUPCZUQEZWEUPUQOWMUICZUKEZWEWLWNUQUKUPUIULUHULUHUHAUGOUHPQRZRUMUJUMUJUJAB
    OUJPQRZSWEWOUIUKOTQQRVSWFVSUQCZUPEZWFUQUPOWSUKCZUIEZWFWRWTUPUIUQUKWQRWPSWFXAUKUIOTQQRSRWGWKWEWFN
    TQUOWGUIUKMTQQQZSVHVQUNUOOTQQRVBVIVBURCZUNEZVIURUNOXDUOCZUNEZVIXCXEUNUNURUOXBRUNPSVIXFUOUNOTQQRS
    RVJVNVHVINTQUTVJUNUOMTQQQUAUBUCUD $.

  $( t4_53: PM *4.53, Vol. I (1910) p. 125. Lean PM.t4_53, PM/Replay2.lean line 525. $)
  t4_53 $p |- ( -. ( p /\ -. q ) <-> ( -. p \/ q ) ) $=
    ( wn wo wa wb t4_52 t4_12 iffMph ax-mp iffSymmh )
    ACBDZABCEZCZMLCFZLNFZABGOPMLHIJK $.

  $( t4_56: PM *4.56, Vol. I (1910) p. 125. Lean PM.t4_56, PM/Replay2.lean line 534. $)
  t4_56 $p |- ( ( -. p /\ -. q ) <-> -. ( p \/ q ) ) $=
    ( wn wa wo t4_54 wb wi t4_13 iffMprh ax-sum ax-mp iffMph iffIh t4_11 iffTransh )
    ACBCZDAQCZEZCZABEZCZAQFSUAGZTUBGZSUARBHSUAHBRBIZJARBKLBRHUASHBRUEMABRKLNUCUDSUAOMLP $.

  $( t4_57: PM *4.57, Vol. I (1910) p. 125. Lean PM.t4_57, PM/Replay2.lean line 545. $)
  t4_57 $p |- ( -. ( -. p /\ -. q ) <-> ( p \/ q ) ) $=
    ( wo wn wa wb t4_56 t4_12 iffMph ax-mp iffSymmh )
    ABCZADBDEZDZMLDFZLNFZABGOPMLHIJK $.

  $( t4_61: PM *4.61, Vol. I (1910) p. 126. Lean PM.t4_61, PM/Replay2.lean line 552. $)
  t4_61 $p |- ( -. ( p -> q ) <-> ( p /\ -. q ) ) $=
    ( wi wn wo wa wb t4_6 t4_11 iffMph ax-mp t4_52 iffSymmh iffTransh )
    ABCZDZADBEZDZABDFZOQGZPRGZABHTUAOQIJKSRABLMN $.

  $( t4_65: PM *4.65, Vol. I (1910) p. 126. Lean PM.t4_65, PM/Replay2.lean line 560. $)
  t4_65 $p |- ( -. ( -. p -> q ) <-> ( -. p /\ -. q ) ) $=
    ( wn wi wo wa wb t4_64 t4_11 iffMph ax-mp t4_56 iffSymmh iffTransh )
    ACZBDZCZABEZCZOBCFZPRGZQSGZABHUAUBPRIJKTSABLMN $.

  $( t4_76: PM *4.76, Vol. I (1910) p. 127. Lean PM.t4_76, PM/Replay2.lean line 634. $)
  t4_76 $p |- ( ( ( p -> q ) /\ ( p -> r ) ) <-> ( p -> ( q /\ r ) ) ) $=
    ( wa wi wn wo wb t4_41 df-iff df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp iffSymmh
    )
    ABCDZEZABEZACEZDZAFZTGZUEBGZUECGZDZHZUAUDHZUEBCIUJUFUIEZUIUFEZDZUKUFUIJUNULFZUMFZGZFZUKULUMKURUA
    UDEZUDUAEZDZUKURUSFZUTFZGZFZVAUQVDUOVBUPVCULUSULUFFZUIGZUSUFUILVGUAFZUDGZUSVFVHUIUDUFUAUFUFUAUFM
    UAUFATLNOZPUIUGFZUHFZGZFZUDUGUHKVNUBFZUCFZGZFZUDVMVQVKVOVLVPUGUBUGUGUBUGMUBUGABLNOPUHUCUHUHUCUHM
    UCUHACLNOPQPUDVRUBUCKNOOZQUSVIUAUDLNOOPUMUTUMUIFZUFGZUTUIUFLWAUDFZUAGZUTVTWBUFUAUIUDVSPVJQUTWCUD
    UALNOOPQPVAVEUSUTKNOUKVAUAUDJNOOORS $.

  $( t4_77: PM *4.77, Vol. I (1910) p. 127. Lean PM.t4_77, PM/Replay2.lean line 643. $)
  t4_77 $p |- ( ( ( q -> p ) /\ ( r -> p ) ) <-> ( ( q \/ r ) -> p ) ) $=
    ( wi wa wo t3_44 t2_2 sylAnt ax-add andIh t3_43 ax-mp iffIh )
    BADZCADZEZBCFZADZABCGSODZSPDZESQDTUABRABCHICRABCJIKSOPLMN $.

  $( t4_82: PM *4.82, Vol. I (1910) p. 127. Lean PM.t4_82, PM/Replay2.lean line 700. $)
  t4_82 $p |- ( ( ( p -> q ) /\ ( p -> -. q ) ) <-> -. p ) $=
    ( wi wn wa t2_65 t3_31 ax-mp t2_21 andIh t3_43 iffIh )
    ABCZABDZCZEZADZMOQCCPQCABFMOQGHQMCZQOCZEQPCRSABIANIJQMOKHL $.

  $( t4_83: PM *4.83, Vol. I (1910) p. 127. Lean PM.t4_83, PM/Replay2.lean line 711. $)
  t4_83 $p |- ( ( ( p -> q ) /\ ( -. p -> q ) ) <-> q ) $=
    ( wi wn wa t2_61 t3_31 ax-mp t2_02 andIh t3_43 iffIh )
    ABCZADZBCZEZBMOBCCPBCABFMOBGHBMCZBOCZEBPCQRABINBIJBMOKHL $.

  $( t4_84: PM *4.84, Vol. I (1910) p. 127. Lean PM.t4_84, PM/Replay2.lean line 725. $)
  t4_84 $p |- ( ( p <-> q ) -> ( ( p -> r ) <-> ( q -> r ) ) ) $=
    ( wb wi wa t2_06 andIh t3_47 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-neg cv-or
    cv-mp ax-mp t3_22 syl )
    ABDZBCEZACEZEZUFUEEZFZUFUEDZABEZUGEZBAEZUHEZFZUDUIEZULUNABCGBACGHUOUKUMFZUIEZEZUOUPEZUKUMUGUHIUS
    UOJZURKZUTUOURLVBVAUPKZUTVAVAURUPVAMURUQJZUIKZUPUQUILVEUDJZUIKZUPVDVFUIUIUQUDUQUKJUMJKJZUDUKUMNZ
    VHUQUDVHVHUQVHMUQVHVIOPUDUQABQOPPRUIMSUPVGUDUILOPPSUTVCUOUPLOPPTUAUIUHUGFZEZUIUJEZUGUHUBVKUIJZVJ
    KZVLUIVJLVNVMUJKZVLVMVMVJUJVMMVJUHJUGJKJZUJUHUGNZVPVJUJVPVPVJVPMVJVPVQOPUJVJUFUEQOPPSVLVOUIUJLOP
    PTUC $.

  $( t4_85: PM *4.85, Vol. I (1910) p. 127. Lean PM.t4_85, PM/Replay2.lean line 736. $)
  t4_85 $p |- ( ( p <-> q ) -> ( ( r -> p ) <-> ( r -> q ) ) ) $=
    ( wi wa wb t2_05 andIh t3_47 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-neg cv-or
    cv-mp ax-mp )
    ABDZCADZCBDZDZDZBADZUDUCDZDZEZABFZUCUDFZDZUFUICABGCBAGHUJUBUGEZUEUHEZDZDZUJUMDZUBUGUEUHIUQUJJZUP
    KZURUJUPLUTUSUMKZURUSUSUPUMUSMUPUNJZUOKZUMUNUOLVCUKJZULKZUMVBVDUOULUNUKUNUBJUGJKJZUKUBUGNZVFUNUK
    VFVFUNVFMUNVFVGOPUKUNABQOPPRUOUEJUHJKJZULUEUHNZVHUOULVHVHUOVHMUOVHVIOPULUOUCUDQOPPSUMVEUKULLOPPS
    URVAUJUMLOPPTUA $.

  $( t4_86: PM *4.86, Vol. I (1910) p. 127. Lean PM.t4_86, PM/Replay2.lean line 746. $)
  t4_86 $p |- ( ( p <-> q ) -> ( ( p <-> r ) <-> ( q <-> r ) ) ) $=
    ( wb wi wa t4_21 iffMph t4_22 t3_3 ax-mp syl andIh t3_43 wn wo df-imp cv-refl df-and cv-sym
    cv-trans df-iff cv-or cv-mp )
    ABDZACDZBCDZEZEZUEUGUFEZEZFZUEUFUGDZEZUIUKUEBADZUHUEUOABGHUOUFFUGEUOUHEBACIUOUFUGJKLUEUGFUFEUKAB
    CIUEUGUFJKMULUEUHUJFZEZEZULUNEZUEUHUJNURULOZUQPZUSULUQQVAUTUNPZUSUTUTUQUNUTRUQUEOZUPPZUNUEUPQVDV
    CUMPZUNVCVCUPUMVCRUPUHOUJOPOZUMUHUJSZVFUPUMVFVFUPVFRUPVFVGTUAUMUPUFUGUBTUAUAUCUNVEUEUMQTUAUAUCUS
    VBULUNQTUAUAUDK $.

  $( t4_87: PM *4.87, Vol. I (1910) p. 127. Lean PM.t4_87, PM/Replay2.lean line 757. $)
  t4_87 $p |- ( ( ( ( ( p /\ q ) -> r ) <-> ( p -> ( q -> r ) ) ) /\ ( ( p -> ( q -> r ) ) <-> ( q -> ( p -> r ) ) ) ) /\ ( ( q -> ( p -> r ) ) <-> ( ( q /\ p ) -> r ) ) ) $=
    ( wa wi wb t3_3 t3_31 iffIh t2_04 andIh )
    ABDCEZABCEEZFZMBACEEZFZDOBADCEZFNPLMABCGABCHIMOABCJBACJIKOQBACHBACGIK $.

  $( t5_1: PM *5.1, Vol. I (1910) p. 129. Lean PM.t5_1, PM/Replay2.lean line 764. $)
  t5_1 $p |- ( ( p /\ q ) -> ( p <-> q ) ) $=
    ( wa wi wb t3_4 t3_22 syl andIh t3_43 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or
    cv-mp ax-mp )
    ABCZABDZDZUBBADZDZCZUBABEZDZUDUFABFUBBACUEABGBAFHIUGUBUCUECZDZDZUGUIDZUBUCUEJULUGKZUKLZUMUGUKMUO
    UNUILZUMUNUNUKUIUNNUKUBKZUJLZUIUBUJMURUQUHLZUIUQUQUJUHUQNUJUCKUEKLKZUHUCUEOZUTUJUHUTUTUJUTNUJUTV
    APQUHUJABRPQQSUIUSUBUHMPQQSUMUPUGUIMPQQTUA $.

  $( t5_21: PM *5.21, Vol. I (1910) p. 130. Lean PM.t5_21, PM/Replay2.lean line 869. $)
  t5_21 $p |- ( ( -. p /\ -. q ) -> ( p <-> q ) ) $=
    ( wn wa wb t5_1 t4_11 iffMprh syl )
    ACZBCZDJKEZABEZJKFMLABGHI $.

  $( t5_22: PM *5.22, Vol. I (1910) p. 130. Lean PM.t5_22, PM/Replay2.lean line 875. $)
  t5_22 $p |- ( -. ( p <-> q ) <-> ( ( p /\ -. q ) \/ ( q /\ -. p ) ) ) $=
    ( wb wn wi wo wa t4_51 df-iff df-and df-imp cv-refl cv-sym cv-trans cv-neg cv-or cv-mp t4_61
    andIh t4_39 ax-mp iffTransh )
    ABCZDZABEZDZBAEZDZFZABDGZBADGZFZUEUGGZDZUICZUDUICZUEUGHUOUNUIEZUIUNEZGZUPUNUIIUSUQDZURDZFZDZUPUQ
    URJVCUDUIEZUIUDEZGZUPVCVDDZVEDZFZDZVFVBVIUTVGVAVHUQVDUQUNDZUIFZVDUNUIKVLUDDZUIFZVDVKVMUIUIUNUDUM
    UCUMUIDZUCUEUGJZVOUMUCVOVOUMVOLZUMVOVPMNUCUMABIMNNOZOUILPVDVNUDUIKMNNOURVEURVOUNFZVEUIUNKVSVOUDF
    ZVEVOVOUNUDVQVRPVEVTUIUDKMNNOPOVFVJVDVEJMNUPVFUDUIIMNNNQUFUJCZUHUKCZGUIULCWAWBABRBARSUFUHUJUKTUA
    UB $.

  $( t5_3: PM *5.3, Vol. I (1910) p. 130. Lean PM.t5_3, PM/Replay2.lean line 916. $)
  t5_3 $p |- ( ( ( p /\ q ) -> r ) <-> ( ( p /\ q ) -> ( p /\ r ) ) ) $=
    ( wa wi t3_26 t2_02 ax-mp t2_08 andIh t3_43 syl t3_27 sylCons iffIh )
    ABDZCEZPACDZEZQPAEZQDZSQTEZQQEZDQUAEUBUCTUBABFQTGHQIJQTQKHPACKLPRCACMNO $.

  $( t5_31: PM *5.31, Vol. I (1910) p. 130. Lean PM.t5_31, PM/Replay2.lean line 931. $)
  t5_31 $p |- ( ( r /\ ( p -> q ) ) -> ( p -> ( q /\ r ) ) ) $=
    ( wi wa t3_27 t3_26 t2_02 syl andIh t3_43 ax-mp )
    CABDZEZMACDZEZABCEDNMDZNODZENPDQRCMFNCOCMGACHIJNMOKLABCKI $.

  $( t5_32: PM *5.32, Vol. I (1910) p. 130. Lean PM.t5_32, PM/Replay2.lean line 945. $)
  t5_32 $p |- ( ( p -> ( q <-> r ) ) <-> ( ( p /\ q ) <-> ( p /\ r ) ) ) $=
    ( wb wi wa t4_76 df-iff wn wo df-and df-imp cv-refl cv-sym cv-trans cv-or cv-neg cv-mp iffSymmh
    t3_31 t3_3 iffIh t5_3 iffTransh andIh t4_38 ax-mp )
    ABCDZEZABCEZEZACBEZEZFZABFZACFZDZUNUIUNAUJULFZEZDZUNUIDZAUJULGUTUNUSEZUSUNEZFZVAUNUSHVDVBIZVCIZJ
    ZIZVAVBVCKVHUNUIEZUIUNEZFZVAVHVIIZVJIZJZIZVKVGVNVEVLVFVMVBVIVBUNIZUSJZVIUNUSLVQVPUIJZVIVPVPUSUIV
    PMZUSAIZURJZUIAURLWAVTUHJZUIVTVTURUHVTMURUJIULIJIZUHUJULKZWCURUHWCWCURWCMURWCWDNOUHURBCHNOOPUIWB
    AUHLNOOZPVIVRUNUILNOOQVCVJVCUSIZUNJZVJUSUNLWGUIIZUNJZVJWFWHUNUNUSUIWEQUNMZPVJWIUIUNLNOOQPQVKVOVI
    VJKNOVAVKUNUIHNOOORSUKUOUPEZDZUMUPUOEZDZFZUNUQDZWLWNUKUOCEZWKUKWQABCTABCUAUBABCUCUDUMUPBEZWMUMWR
    ACBTACBUAUBACBUCUDUEWOUNWKWMFZDZEZWOWPEZUKUMWKWMUFXAWOIZWTJZXBWOWTLXDXCWPJZXBXCXCWTWPXCMWTUNWSEZ
    WSUNEZFZWPUNWSHXHXFIZXGIZJZIZWPXFXGKXLUNUQEZUQUNEZFZWPXLXMIZXNIZJZIZXOXKXRXIXPXJXQXFXMXFVPWSJZXM
    UNWSLXTVPUQJZXMVPVPWSUQVSWSWKIWMIJIZUQWKWMKZYBWSUQYBYBWSYBMWSYBYCNOUQWSUOUPHNOOZPXMYAUNUQLNOOQXG
    XNXGWSIZUNJZXNWSUNLYFUQIZUNJZXNYEYGUNUNWSUQYDQWJPXNYHUQUNLNOOQPQXOXSXMXNKNOWPXOUNUQHNOOOPXBXEWOW
    PLNOORUGUD $.

  $( t5_35: PM *5.35, Vol. I (1910) p. 130. Lean PM.t5_35, PM/Replay2.lean line 979. $)
  t5_35 $p |- ( ( ( p -> q ) /\ ( p -> r ) ) -> ( p -> ( q <-> r ) ) ) $=
    ( wi wa wb t3_43 t5_1 sylCons syl )
    ABDACDEABCEZDABCFZDABCGAKLBCHIJ $.

  $( t5_36: PM *5.36, Vol. I (1910) p. 130. Lean PM.t5_36, PM/Replay2.lean line 990. $)
  t5_36 $p |- ( ( p /\ ( p <-> q ) ) <-> ( q /\ ( p <-> q ) ) ) $=
    ( wb wa wi t3_26 t3_27 wn wo df-imp df-and cv-refl cv-sym cv-trans df-iff cv-neg cv-or cv-mp
    syl andIh t3_43 ax-mp t3_35 iffIh )
    AABCZDZBUEDZUFBEZUFUEEZDUFUGEUHUIUFAABEZDZBUFAEZUFUJEZDUFUKEULUMAUEFUFUEUJAUEGZUJBAEZDZUJEZUEUJE
    ZUJUOFUQUPHZUJIZURUPUJJUTUEHZUJIZURUSVAUJUJUPUEUPUJHUOHIHZUEUJUOKZVCUPUEVCVCUPVCLUPVCVDMNUEUPABO
    MNNPZUJLQURVBUEUJJMNNRSTUFAUJUAUBABUCSUNTUFBUEUAUBUGAEZUGUEEZDUGUFEVFVGUGBUODZAUGBEZUGUOEZDUGVHE
    VIVJBUEFUGUEUOBUEGZUPUOEZUEUOEZUJUOGVLUSUOIZVMUPUOJVNVAUOIZVMUSVAUOUOVEUOLQVMVOUEUOJMNNRSTUGBUOU
    AUBBAUCSVKTUGAUEUAUBUD $.

  $( t5_41: PM *5.41, Vol. I (1910) p. 130. Lean PM.t5_41, PM/Replay2.lean line 1013. $)
  t5_41 $p |- ( ( ( p -> q ) -> ( p -> r ) ) <-> ( p -> ( q -> r ) ) ) $=
    ( wi t2_86 t2_77 iffIh )
    ABDACDDABCDDABCEABCFG $.

  $( t5_42: PM *5.42, Vol. I (1910) p. 130. Lean PM.t5_42, PM/Replay2.lean line 1016. $)
  t5_42 $p |- ( ( p -> ( q -> r ) ) <-> ( p -> ( q -> ( p /\ r ) ) ) ) $=
    ( wi wa wb t4_87 link1 iffSymmh t5_3 iffTransh )
    ABCDDZABEZACEZDZABNDDZLMCDZOQLQLFLBACDDZFRBAEZCDFABCGHIABCJKOPFPBANDDZFTSNDFABNGHK $.

  $( t5_44: PM *5.44, Vol. I (1910) p. 130. Lean PM.t5_44, PM/Replay2.lean line 1028. $)
  t5_44 $p |- ( ( p -> q ) -> ( ( p -> r ) <-> ( p -> ( q /\ r ) ) ) ) $=
    ( wi wa wb t4_76 iffMph t5_3 ax-mp t3_27 sylCons syl iffIh t5_32 iffMprh )
    ABDZACDZEZQABCEZDZEZFZQRUAFDZSUBSUADZSUBDZSUAABCGHUEUFQRUAIHJUBRDZUBSDZUBUARQUAKATCBCKLMUGUHQUAR
    IHJNUDUCQRUAOPJ $.

  $( t5_5: PM *5.5, Vol. I (1910) p. 130. Lean PM.t5_5, PM/Replay2.lean line 1046. $)
  t5_5 $p |- ( p -> ( ( p -> q ) <-> q ) ) $=
    ( wi wa wb t3_35 t3_3 ax-mp t2_02 andIh t3_43 wn wo df-imp cv-refl df-and cv-sym cv-trans
    df-iff cv-or cv-mp )
    AABCZBCZCZABUBCZCZDZAUBBEZCZUDUFAUBDBCUDABFAUBBGHUEUFABIAUEIHJUGAUCUEDZCZCZUGUICZAUCUEKULUGLZUKM
    ZUMUGUKNUOUNUIMZUMUNUNUKUIUNOUKALZUJMZUIAUJNURUQUHMZUIUQUQUJUHUQOUJUCLUELMLZUHUCUEPZUTUJUHUTUTUJ
    UTOUJUTVAQRUHUJUBBSQRRTUIUSAUHNQRRTUMUPUGUINQRRUAH $.

  $( t5_501: PM *5.501, Vol. I (1910) p. 130. Lean PM.t5_501, PM/Replay2.lean line 1057. $)
  t5_501 $p |- ( p -> ( q <-> ( p <-> q ) ) ) $=
    ( wb wi wa t5_1 t3_3 ax-mp t3_35 t3_26 wn wo df-imp df-and cv-refl cv-sym cv-trans df-iff
    cv-neg cv-or cv-mp sylMid andIh t3_43 )
    ABABCZDZDZAUEBDZDZEZABUECZDZUGUIABEUEDUGABFABUEGHAABDZBUEAUMEBDAUMBDDABIAUMBGHUMBADZEZUMDZUEUMDZ
    UMUNJUPUOKZUMLZUQUOUMMUSUEKZUMLZUQURUTUMUMUOUEUOUMKUNKLKZUEUMUNNZVBUOUEVBVBUOVBOUOVBVCPQUEUOABRP
    QQSUMOTUQVAUEUMMPQQUAUBUCUJAUFUHEZDZDZUJULDZAUFUHUDVFUJKZVELZVGUJVEMVIVHULLZVGVHVHVEULVHOVEAKZVD
    LZULAVDMVLVKUKLZULVKVKVDUKVKOVDUFKUHKLKZUKUFUHNZVNVDUKVNVNVDVNOVDVNVOPQUKVDBUERPQQTULVMAUKMPQQTV
    GVJUJULMPQQUAH $.

  $( t5_53: PM *5.53, Vol. I (1910) p. 130. Lean PM.t5_53, PM/Replay2.lean line 1070. $)
  t5_53 $p |- ( ( ( ( p \/ q ) \/ r ) -> s ) <-> ( ( ( p -> s ) /\ ( q -> s ) ) /\ ( r -> s ) ) ) $=
    ( wo wi wa t4_77 iffSymmh wb t4_36 ax-mp iffTransh )
    ABEZCEDFZNDFZCDFZGZADFBDFGZQGZRODNCHIPSJRTJSPDABHIPSQKLM $.

  $( t5_6: PM *5.6, Vol. I (1910) p. 130. Lean PM.t5_6, PM/Replay2.lean line 1127. $)
  t5_6 $p |- ( ( ( p /\ -. q ) -> r ) <-> ( p -> ( q \/ r ) ) ) $=
    ( wn wa wi wo wb t4_87 link1 t4_64 t4_85 ax-mp iffTransh )
    ABDZECFZAOCFZFZABCGZFZPRHROACFFZHUAOAECFHAOCIJQSHRTHBCKQSALMN $.

  $( t5_63: PM *5.63, Vol. I (1910) p. 131. Lean PM.t5_63, PM/Replay2.lean line 1156. $)
  t5_63 $p |- ( ( p \/ q ) <-> ( p \/ ( -. p /\ q ) ) ) $=
    ( wo wn wa t4_31 wi t4_13 iffMph ax-sum ax-mp iffMprh iffIh iffTransh t5_62 iffSymmh t3_22 )
    ABCZABADZEZCZASBEZCZRTACZUARTSDZCZUDRBUECZUFRBACZUGABFUHUGAUEGZUHUGGAUEAHZIZBAUEJKUEAGZUGUHGAUEU
    JLZBUEAJKMNUFUGBSOPNUFUDULUFUDGUMTUEAJKUIUDUFGUKTAUEJKMNTAFNUAUCTUBGUAUCGBSQATUBJKUBTGUCUAGSBQAU
    BTJKMN $.

$( ==== Added to Part 1: theorems of *1-*5 that Part 6 cites and pm.mm lacks, with those their proofs cite, written from their Lean proof terms by scripts/pm_mm/pm_mm.py. $)

  $( t4_7: PM *4.7, Vol. I (1910) p. 126; Lean PM.t4_7; cited by a theorem added here. $)
  t4_7 $p |- ( ( p -> q ) <-> ( p -> ( p /\ q ) ) ) $=
    ( wi wa t2_08 t3_43 t3_3 ax-mp t3_27 t2_05 iffIh )
    ABCZAABDZCZAACZLNCZAEOLDNCOPCAABFOLNGHHMBCNLCABIAMBJHK $.

  $( t4_71: PM *4.71, Vol. I (1910) p. 126; Lean PM.t4_71; cited by Part 6. $)
  t4_71 $p |- ( ( p -> q ) <-> ( p <-> ( p /\ q ) ) ) $=
    ( wi wa wb t4_7 t3_26 t3_21 wn wo df-imp cv-refl df-and cv-sym cv-trans df-iff cv-or cv-mp
    ax-mp cv-neg iffIh andIh t4_22 )
    ABCZAABDZCZEZUFAUEEZEZDUDUHEUGUIABFUFUHUEACZUFUHCZABGUJUFUFUJDZCZCZUJUKCZUFUJHUNUJIZUMJZUOUJUMKU
    QUPUKJZUOUPUPUMUKUPLUMUFIZULJZUKUFULKUTUSUHJZUKUSUSULUHUSLULUSUPJIZUHUFUJMZVBULUHVBVBULVBLULVBVC
    NOUHULAUEPNOOZQUKVAUFUHKNOOQUOURUJUKKNOORSULUFCZUHUFCZUFUJGVEULIZUFJZVFULUFKVHUHIZUFJZVFVGVIUFUF
    ULUHVDTUFLQVFVJUHUFKNOORUAUBUDUFUHUCS $.

  $( t4_72: PM *4.72, Vol. I (1910) p. 126; Lean PM.t4_72; cited by a theorem added here. $)
  t4_72 $p |- ( ( p -> q ) <-> ( q <-> ( p \/ q ) ) ) $=
    ( wi wo wb wn wa t4_1 t4_71 iffTransh t4_21 t4_12 iffSymmh t4_57 iffSylCons iffSylAnt andIh
    t4_38 df-imp cv-refl df-iff df-and cv-sym cv-trans cv-neg cv-or cv-mp ax-mp t4_31 )
    ABCZBBADZEZBABDZEZUJBBFZAFZGZFZEZULUJUOUQEZUSUJUOUPCUTABHUOUPIJUTUQUOEZUSUOUQKUSVABUQLMJJBURCZBU
    KCZEZURBCZUKBCZEZGZUSULEZVDVGURUKBBANZOURUKBVJPQVHVBVEGZVCVFGZEZCZVHVICZVBVEVCVFRVNVHFZVMDZVOVHV
    MSVQVPVIDZVOVPVPVMVIVPTVMVKVLCZVLVKCZGZVIVKVLUAWAVSFZVTFZDZFZVIVSVTUBWEUSULCZULUSCZGZVIWEWFFZWGF
    ZDZFZWHWDWKWBWIWCWJVSWFVSVKFZVLDZWFVKVLSWNUSFZULDZWFWMWOVLULVKUSVKVBFVEFDFZUSVBVEUBZWQVKUSWQWQVK
    WQTVKWQWRUCUDUSVKBURUAUCUDUDZUEVLVCFVFFDFZULVCVFUBZWTVLULWTWTVLWTTVLWTXAUCUDULVLBUKUAUCUDUDZUFWF
    WPUSULSUCUDUDUEVTWGVTVLFZVKDZWGVLVKSXDULFZUSDZWGXCXEVKUSVLULXBUEZWSUFWGXFULUSSUCUDUDUEUFUEWHWLWF
    WGUBUCUDVIWHUSULUAUCUDUDUDUFVOVRVHVISUCUDUDUGUHJVCBUMCZEZVFUMBCZEZGZULUNEZXIXKUKUMBBAUIZOUKUMBXN
    PQXLVLXHXJGZEZCZXLXMCZVCVFXHXJRXQXLFZXPDZXRXLXPSXTXSXMDZXRXSXSXPXMXSTXPVLXOCZXOVLCZGZXMVLXOUAYDY
    BFZYCFZDZFZXMYBYCUBYHULUNCZUNULCZGZXMYHYIFZYJFZDZFZYKYGYNYEYLYFYMYBYIYBXCXODZYIVLXOSYPXEUNDZYIXC
    XEXOUNXGXOXHFXJFDFZUNXHXJUBZYRXOUNYRYRXOYRTXOYRYSUCUDUNXOBUMUAUCUDUDZUFYIYQULUNSUCUDUDUEYCYJYCXO
    FZVLDZYJXOVLSUUBUNFZULDZYJUUAUUCVLULXOUNYTUEXBUFYJUUDUNULSUCUDUDUEUFUEYKYOYIYJUBUCUDXMYKULUNUAUC
    UDUDUDUFXRYAXLXMSUCUDUDUGUHJ $.

  $( t4_74: PM *4.74, Vol. I (1910) p. 127; Lean PM.t4_74; cited by a theorem added here. $)
  t4_74 $p |- ( -. p -> ( q <-> ( p \/ q ) ) ) $=
    ( wn wi wo wb t2_21 t4_72 iffMph syl )
    ACABDZBABEFZABGKLABHIJ $.

  $( t5_61: PM *5.61, Vol. I (1910) p. 130; Lean PM.t5_61; cited by Part 6. $)
  t5_61 $p |- ( ( ( p \/ q ) /\ -. q ) <-> ( p /\ -. q ) ) $=
    ( wo wn wa t4_3 wb wi t4_74 ax-perm sylCons sylAnt andIh t3_47 df-imp cv-refl df-and cv-sym
    cv-trans df-iff cv-neg cv-or cv-mp ax-mp syl t5_32 iffMph iffSymmh iffTransh )
    ABCZBDZEZUKAEZAUKEULUKUJEZUMUJUKFUMUNUKAUJGZHZUMUNGZUKABACZGZUOBAIAURHZAUJHZHZURAHZUJAHZHZEZUSUO
    HZVBVEAURUJBAJKUJURAABJLMVFUTVCEZVAVDEZHZHZVFVGHZUTVCVAVDNVKVFDZVJCZVLVFVJOVNVMVGCZVLVMVMVJVGVMP
    VJVHDZVICZVGVHVIOVQUSDZUOCZVGVPVRVIUOVHUSVHUTDVCDCDZUSUTVCQZVTVHUSVTVTVHVTPVHVTWARSUSVHAURTRSSUA
    VIVADVDDCDZUOVAVDQZWBVIUOWBWBVIWBPVIWBWCRSUOVIAUJTRSSUBVGVSUSUOORSSUBVLVOVFVGORSSUCUDUEUPUQUKAUJ
    UFUGUDUHUIUKAFUI $.

$( ==== Part 2. Not from PM's text: sorts, variables, formula building. $)
$( ---- The sorts: one typecode per type used (fixed types). ind: individuals (Lean V Ty.ind); p1, p2:
   predicative functions of one and of two individuals (V (Ty.pred1 Ty.ind), V (Ty.pred2 Ty.ind Ty.ind)),
   PM's phi!x and f!(x, y); ab0, ab00, ab000: real function variables of one, two, three individuals (Lean's
   phi : V ind -> QF V, as terms); ab1, ab2: functions of a p1, of a p2. Terms of ind, p1, p2 are variables
   only (no syntax axiom builds one), so only variables are ever bound. A variable token's suffix names its
   sort: ! p1, !! p2, 2 ab00, 3 ab000, ' ab1, '' ab2, none ind, ab0 and wff. $)
$c ind p1 p2 ab0 ab1 ab2 ab00 ab000 $.
$c all \ . ex fimp fiff all2 all3 ex2 ex3 fimp2 fiff2 = $.
$v x y z w u v t i j k $.
$v x! y! z! w! f! g! ph! ps! $.
$v x!! y!! f!! g!! $.
$v ph ps ch th $.
$v ph' ps' ch' $.
$v ph'' $.
$v ph2 ps2 ch2 $.
$v ph3 ps3 $.
v.x $f ind x $.
v.y $f ind y $.
v.z $f ind z $.
v.w $f ind w $.
v.u $f ind u $.
v.v $f ind v $.
v.t $f ind t $.
v.i $f ind i $.
v.j $f ind j $.
v.k $f ind k $.
v.x_p $f p1 x! $.
v.y_p $f p1 y! $.
v.z_p $f p1 z! $.
v.w_p $f p1 w! $.
v.f_p $f p1 f! $.
v.g_p $f p1 g! $.
v.ph_p $f p1 ph! $.
v.ps_p $f p1 ps! $.
v.x_pp $f p2 x!! $.
v.y_pp $f p2 y!! $.
v.f_pp $f p2 f!! $.
v.g_pp $f p2 g!! $.
v.ph $f ab0 ph $.
v.ps $f ab0 ps $.
v.ch $f ab0 ch $.
v.th $f ab0 th $.
v.ph_f $f ab1 ph' $.
v.ps_f $f ab1 ps' $.
v.ch_f $f ab1 ch' $.
v.ph_ff $f ab2 ph'' $.
v.ph2 $f ab00 ph2 $.
v.ps2 $f ab00 ps2 $.
v.ch2 $f ab00 ch2 $.
v.ph3 $f ab000 ph3 $.
v.ps3 $f ab000 ps3 $.

$( ---- Formula building, as Lean's QF builds formulas (PM/Quant.lean). A real function variable applied to
   a variable is a formula (Lean phi y); a predicative function applied to individuals is one (QF.app1,
   QF.app2: f!x, f!(x, y)); (x).phi x is ( all ph ) (QF.all phi); Lean's fun x => p is ( \ x . p ). A
   function of two or three individuals applied to its first argument is a function of the rest (Lean's
   partial application phi x), so phi(x, y) is ( ( ph2 x ) y ). $)
wap $a wff ( ph x ) $.
wap-p1 $a wff ( ph' x! ) $.
wap-p2 $a wff ( ph'' x!! ) $.
wapp1 $a wff ( f! x ) $.
wapp2 $a wff ( f!! x y ) $.
wall $a wff ( all ph ) $.
wall-p1 $a wff ( all ph' ) $.
wall-p2 $a wff ( all ph'' ) $.
tlam $a ab0 ( \ x . p ) $.
tlam-p1 $a ab1 ( \ x! . p ) $.
tlam-p2 $a ab2 ( \ x!! . p ) $.
tlam2 $a ab00 ( \ x . ph ) $.
tlam3 $a ab000 ( \ x . ph2 ) $.
tap2 $a ab0 ( ph2 x ) $.
tap3 $a ab00 ( ph3 x ) $.
$( syntax for the defined signs of *10.01-*10.03, *11.01-*11.06 and *13.01, so that statements read as Lean
   states them; they assert nothing, and the df- judgments of Part 3 say what they abbreviate. $)
wex $a wff ( ex ph ) $.
wex-p1 $a wff ( ex ph' ) $.
wex-p2 $a wff ( ex ph'' ) $.
wfimp $a wff ( fimp ph ps ) $.
wfimp-p1 $a wff ( fimp ph' ps' ) $.
wfiff $a wff ( fiff ph ps ) $.
wfiff-p1 $a wff ( fiff ph' ps' ) $.
wall2 $a wff ( all2 ph2 ) $.
wall3 $a wff ( all3 ph3 ) $.
wex2 $a wff ( ex2 ph2 ) $.
wex3 $a wff ( ex3 ph3 ) $.
wfimp2 $a wff ( fimp2 ph2 ps2 ) $.
wfiff2 $a wff ( fiff2 ph2 ps2 ) $.
wident $a wff ( x = y ) $.
$( ==== Part 3. From PM's text: *10.1, *10.11, *10.12 at two types, *12.1, *12.11, and the definitions (*10.01-*10.03, *11.01-*11.06, *13.01) as judgments. $)
$( ax-10.1: PM *10.1, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \vdash:(x).\phi x.\supset \phi y. Here: individuals (Lean PM.QThm.inst at PM.Ty.ind). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
ax-10.1 $a |- ( ( all ph ) -> ( ph y ) ) $.
$( ax-10.11: PM *10.11, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi y. Here: individuals (PM.QThm.gen). PM states it in words: if phi y is true whatever possible argument y may be, then (x).phi x is true; the y of the hypothesis is bound there, hence $d y ph. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d y ph $. ax-10.11.1 $e |- ( ph y ) $. ax-10.11 $a |- ( all ph ) $. $}
$( ax-10.12: PM *10.12, Vol. I (1910) p. 146. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \vdash\colon\ldotp (x).p\lor\phi x.\supset:p.\lor.(x).\phi x. Here: individuals (PM.QThm.distrib). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x p $. $d x ph $.
  ax-10.12 $a |- ( ( all ( \ x . ( p \/ ( ph x ) ) ) ) -> ( p \/ ( all ph ) ) ) $. $}
$( ax-10.1-p1: PM *10.1, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \vdash:(x).\phi x.\supset \phi y. Here: predicative functions of an individual (PM.QThm.inst at Ty.pred1 Ty.ind). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
ax-10.1-p1 $a |- ( ( all ph' ) -> ( ph' y! ) ) $.
$( ax-10.11-p1: PM *10.11, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi y. Here: predicative functions of an individual (PM.QThm.gen). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d y! ph' $. ax-10.11-p1.1 $e |- ( ph' y! ) $. ax-10.11-p1 $a |- ( all ph' ) $. $}
$( ax-10.12-p1: PM *10.12, Vol. I (1910) p. 146. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \vdash\colon\ldotp (x).p\lor\phi x.\supset:p.\lor.(x).\phi x. Here: predicative functions of an individual (PM.QThm.distrib). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x! p $. $d x! ph' $.
  ax-10.12-p1 $a |- ( ( all ( \ x! . ( p \/ ( ph' x! ) ) ) ) -> ( p \/ ( all ph' ) ) ) $. $}
$( ax-12.1: PM *12.1, Vol. I (1910) p. 174. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \vdash:(\exists f):\phi x.\equiv_{x}.f!x\quad\text{Pp}. Here: the axiom of reducibility for a function of an individual (PM.QThm.red1, which needs the system's flag S.red = true): f ranges over the predicative functions. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d f! ph $.
  ax-12.1 $a |- ( ex ( \ f! . ( fiff ph ( \ x . ( f! x ) ) ) ) ) $. $}
$( ax-12.11: PM *12.11, Vol. I (1910) p. 174. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \vdash:(\exists f):\phi(x,y).\equiv_{x,y}.f!(x,y)\quad\text{Pp}. Here: the axiom of reducibility for a function of two individuals (PM.QThm.red2), as the constructor states it, without the sign of *11.06. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d f!! ph2 $. $d x y $. $d x ph2 $. $d y ph2 $.
  ax-12.11 $a |- ( ex ( \ f!! . ( all ( \ x . ( all ( \ y . ( ( ( ph2 x ) y ) <-> ( f!! x y ) ) ) ) ) ) ) ) $. $}
$( df-ex: PM *10.01, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \exists x).\phi x.=.{\sim}(x).{\sim}\phi x \quad\text{Df}. Here: at individuals (PM.QF.ex). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x ph $. df-ex $a |- [ ( ex ph ) =Df -. ( all ( \ x . -. ( ph x ) ) ) ] $. $}
$( df-ex-p1: PM *10.01, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \exists x).\phi x.=.{\sim}(x).{\sim}\phi x \quad\text{Df}. Here: at p1 (PM.QF.ex). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x! ph' $. df-ex-p1 $a |- [ ( ex ph' ) =Df -. ( all ( \ x! . -. ( ph' x! ) ) ) ] $. $}
$( df-ex-p2: PM *10.01, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \exists x).\phi x.=.{\sim}(x).{\sim}\phi x \quad\text{Df}. Here: at p2, for the statement of *12.11 (PM.QF.ex). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x!! ph'' $. df-ex-p2 $a |- [ ( ex ph'' ) =Df -. ( all ( \ x!! . -. ( ph'' x!! ) ) ) ] $. $}
$( df-fimp: PM *10.02, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi x\supset_{x}\psi x.=.(x).\phi x\supset\psi x \quad\text{Df}. Here: at individuals (PM.QF.fimp). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x ph $. $d x ps $. df-fimp $a |- [ ( fimp ph ps ) =Df ( all ( \ x . ( ( ph x ) -> ( ps x ) ) ) ) ] $. $}
$( df-fimp-p1: PM *10.02, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi x\supset_{x}\psi x.=.(x).\phi x\supset\psi x \quad\text{Df}. Here: at p1 (PM.QF.fimp). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x! ph' $. $d x! ps' $.
  df-fimp-p1 $a |- [ ( fimp ph' ps' ) =Df ( all ( \ x! . ( ( ph' x! ) -> ( ps' x! ) ) ) ) ] $. $}
$( df-fiff: PM *10.03, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi x\equiv_{x}\psi x.=.(x).\phi x\equiv\psi x \quad\text{Df}. Here: at individuals (PM.QF.fiff). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x ph $. $d x ps $. df-fiff $a |- [ ( fiff ph ps ) =Df ( all ( \ x . ( ( ph x ) <-> ( ps x ) ) ) ) ] $. $}
$( df-fiff-p1: PM *10.03, Vol. I (1910) p. 145. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi x\equiv_{x}\psi x.=.(x).\phi x\equiv\psi x \quad\text{Df}. Here: at p1 (PM.QF.fiff). Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x! ph' $. $d x! ps' $.
  df-fiff-p1 $a |- [ ( fiff ph' ps' ) =Df ( all ( \ x! . ( ( ph' x! ) <-> ( ps' x! ) ) ) ) ] $. $}
$( df-all2: PM *11.01, Vol. I (1910) p. 159. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): x,y).\phi(x,y).=:(x):(y).\phi(x,y) \quad\text{Df}. Here: PM.QF.all2. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x y $. $d x ph2 $. $d y ph2 $.
  df-all2 $a |- [ ( all2 ph2 ) =Df ( all ( \ x . ( all ( \ y . ( ( ph2 x ) y ) ) ) ) ) ] $. $}
$( df-all3: PM *11.02, Vol. I (1910) p. 159. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): x,y,z).\phi(x,y,z).=:(x):(y,z).\phi(x,y,z) \quad\text{Df}. Here: PM.QF.all3. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x y $. $d x z $. $d y z $. $d x ph3 $. $d y ph3 $. $d z ph3 $.
  df-all3 $a |- [ ( all3 ph3 ) =Df ( all ( \ x . ( all2 ( \ y . ( \ z . ( ( ( ph3 x ) y ) z ) ) ) ) ) ) ] $. $}
$( df-ex2: PM *11.03, Vol. I (1910) p. 159. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \exists x,y).\phi(x,y).=:(\exists x):(\exists y).\phi(x,y) \quad\text{Df}. Here: PM.QF.ex2. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x y $. $d x ph2 $. $d y ph2 $.
  df-ex2 $a |- [ ( ex2 ph2 ) =Df ( ex ( \ x . ( ex ( \ y . ( ( ph2 x ) y ) ) ) ) ) ] $. $}
$( df-ex3: PM *11.04, Vol. I (1910) p. 159. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \exists x,y,z).\phi(x,y,z).=:(\exists x):(\exists y,z).\phi(x,y,z) \quad\text{Df}. Here: PM.QF.ex3. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x y $. $d x z $. $d y z $. $d x ph3 $. $d y ph3 $. $d z ph3 $.
  df-ex3 $a |- [ ( ex3 ph3 ) =Df ( ex ( \ x . ( ex2 ( \ y . ( \ z . ( ( ( ph3 x ) y ) z ) ) ) ) ) ) ] $. $}
$( df-fimp2: PM *11.05, Vol. I (1910) p. 159. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi(x,y).\supset_{x,y}.\psi(x,y):=:(x,y):\phi(x,y).\supset.\psi(x,y) \quad\text{Df}. Here: PM.QF.fimp2. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x y $. $d x ph2 $. $d y ph2 $. $d x ps2 $. $d y ps2 $.
  df-fimp2 $a |- [ ( fimp2 ph2 ps2 ) =Df ( all2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) -> ( ( ps2 x ) y ) ) ) ) ) ] $. $}
$( df-fiff2: PM *11.06, Vol. I (1910) p. 159. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): \phi(x,y).\equiv_{x,y}.\psi(x,y):=:(x,y):\phi(x,y).\equiv.\psi(x,y) \quad\text{Df}. Here: PM.QF.fiff2. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
${ $d x y $. $d x ph2 $. $d y ph2 $. $d x ps2 $. $d y ps2 $.
  df-fiff2 $a |- [ ( fiff2 ph2 ps2 ) =Df ( all2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) <-> ( ( ps2 x ) y ) ) ) ) ) ] $. $}
$( df-ident: PM *13.01, Vol. I (1910) p. 177. Formula as data/vol1.jsonl extracts it from the transcription (a fragment: words, and an opening parenthesis, may be missing): x=y.=:(\phi):\phi!x.\supset.\phi!y \quad\text{Df}. Here: PM.QF.ident at individuals: phi ranges over the predicative functions. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)
df-ident $a |- [ ( x = y ) =Df ( all ( \ ph! . ( ( ph! x ) -> ( ph! y ) ) ) ) ] $.

$( ==== Part 4. Not from PM's text: the judgment rules, scaffolding. Putting a variable into a function is
   beta, as the judgment [ A =Df B ] of Part 1 widened from 'the same formula once the definitions are
   unfolded' to 'the same formula once the definitions are unfolded and every abstraction applied to a
   variable is reduced, up to the names of bound variables and to eta under a quantifier'. The rules are
   modelled on hol.mm's ax-beta, ax-17, ax-distrc, ax-distrl and ax-hbl1, stated as judgments, never as an
   equality: no rule mentions the sign of identity, and none asserts a formula. They are used only through
   cv-mp. $)

$( Beta for an abstraction over an individual, applied to an individual y: at x itself; where x does not
   occur; through -. and \/; at a function variable or a predicative function applied to x; at a predicative
   function of two individuals with x in its first or its second place (what *12.11 needs; there is no
   single rule for both places at once); through a quantifier over another individual (both $d: no
   capture), over x itself (shadowing), or over a p1. $)
cv-beta0 $a |- [ ( ( \ x . p ) x ) =Df p ] $.
${ $d x p $. cv-bvac0 $a |- [ ( ( \ x . p ) y ) =Df p ] $. $}
cv-bneg0 $a |- [ ( ( \ x . -. p ) y ) =Df -. ( ( \ x . p ) y ) ] $.
cv-bor0 $a |- [ ( ( \ x . ( p \/ q ) ) y ) =Df ( ( ( \ x . p ) y ) \/ ( ( \ x . q ) y ) ) ] $.
${ $d x ph $. cv-bap0 $a |- [ ( ( \ x . ( ph x ) ) y ) =Df ( ph y ) ] $. $}
cv-bapp0 $a |- [ ( ( \ x . ( f! x ) ) y ) =Df ( f! y ) ] $.
${ $d x z $. cv-bapp2a $a |- [ ( ( \ x . ( f!! x z ) ) y ) =Df ( f!! y z ) ] $. $}
${ $d x z $. cv-bapp2b $a |- [ ( ( \ x . ( f!! z x ) ) y ) =Df ( f!! z y ) ] $. $}
${ $d x z $. $d y z $.
  cv-ball00 $a |- [ ( ( \ x . ( all ( \ z . p ) ) ) y ) =Df ( all ( \ z . ( ( \ x . p ) y ) ) ) ] $. $}
cv-bsh0 $a |- [ ( ( \ x . ( all ( \ x . p ) ) ) y ) =Df ( all ( \ x . p ) ) ] $.
cv-ball01 $a |- [ ( ( \ x . ( all ( \ z! . p ) ) ) y ) =Df ( all ( \ z! . ( ( \ x . p ) y ) ) ) ] $.

$( The same for an abstraction over a predicative function of an individual, applied to one. $)
cv-beta1 $a |- [ ( ( \ x! . p ) x! ) =Df p ] $.
${ $d x! p $. cv-bvac1 $a |- [ ( ( \ x! . p ) y! ) =Df p ] $. $}
cv-bneg1 $a |- [ ( ( \ x! . -. p ) y! ) =Df -. ( ( \ x! . p ) y! ) ] $.
cv-bor1 $a |- [ ( ( \ x! . ( p \/ q ) ) y! ) =Df ( ( ( \ x! . p ) y! ) \/ ( ( \ x! . q ) y! ) ) ] $.
${ $d x! ph' $. cv-bap1 $a |- [ ( ( \ x! . ( ph' x! ) ) y! ) =Df ( ph' y! ) ] $. $}
cv-bapp1 $a |- [ ( ( \ x! . ( x! z ) ) y! ) =Df ( y! z ) ] $.
${ $d x! z! $. $d y! z! $.
  cv-ball11 $a |- [ ( ( \ x! . ( all ( \ z! . p ) ) ) y! ) =Df ( all ( \ z! . ( ( \ x! . p ) y! ) ) ) ] $. $}
cv-bsh1 $a |- [ ( ( \ x! . ( all ( \ x! . p ) ) ) y! ) =Df ( all ( \ x! . p ) ) ] $.
cv-ball10 $a |- [ ( ( \ x! . ( all ( \ z . p ) ) ) y! ) =Df ( all ( \ z . ( ( \ x! . p ) y! ) ) ) ] $.

$( Congruence under a quantifier and inside a redex, and change of bound variable. The two rules at p2 are
   what the statement of *12.11 needs, whose sign of *11.06 stands under the quantifier over predicative
   functions of two individuals; no proof in this file needs beta or a change of variable at p2. $)
${ cv-all0.1 $e |- [ p =Df q ] $. cv-all0 $a |- [ ( all ( \ x . p ) ) =Df ( all ( \ x . q ) ) ] $. $}
${ cv-all1.1 $e |- [ p =Df q ] $. cv-all1 $a |- [ ( all ( \ x! . p ) ) =Df ( all ( \ x! . q ) ) ] $. $}
${ cv-all-p2.1 $e |- [ p =Df q ] $. cv-all-p2 $a |- [ ( all ( \ x!! . p ) ) =Df ( all ( \ x!! . q ) ) ] $. $}
${ cv-red0.1 $e |- [ p =Df q ] $. cv-red0 $a |- [ ( ( \ x . p ) y ) =Df ( ( \ x . q ) y ) ] $. $}
${ cv-red1.1 $e |- [ p =Df q ] $. cv-red1 $a |- [ ( ( \ x! . p ) y! ) =Df ( ( \ x! . q ) y! ) ] $. $}
${ cv-red-p2.1 $e |- [ p =Df q ] $. cv-red-p2 $a |- [ ( ( \ x!! . p ) y!! ) =Df ( ( \ x!! . q ) y!! ) ] $. $}
${ $d x y $. $d y p $. cv-cbv0.1 $e |- [ ( ( \ x . p ) y ) =Df q ] $.
  cv-cbv0 $a |- [ ( all ( \ x . p ) ) =Df ( all ( \ y . q ) ) ] $. $}
${ $d x! y! $. $d y! p $. cv-cbv1.1 $e |- [ ( ( \ x! . p ) y! ) =Df q ] $.
  cv-cbv1 $a |- [ ( all ( \ x! . p ) ) =Df ( all ( \ y! . q ) ) ] $. $}

$( Eta under a quantifier (Lean writes (y).phi(x, y) as .all (phi x)). $)
${ $d x ph $. cv-eta0 $a |- [ ( all ph ) =Df ( all ( \ x . ( ph x ) ) ) ] $. $}
${ $d x! ph' $. cv-eta1 $a |- [ ( all ph' ) =Df ( all ( \ x! . ( ph' x! ) ) ) ] $. $}

$( Functions of two and three individuals (curried): beta at the first argument of an abstraction of two or
   three arguments, and at a function variable whose first argument is the one put in (the second alone is
   cv-bap0 at ( ph2 y )), with or without the other arguments the same variable. $)
${ $d x y $. $d y z $.
  cv-bl2 $a |- [ ( ( ( \ x . ( \ y . p ) ) z ) w ) =Df ( ( \ y . ( ( \ x . p ) z ) ) w ) ] $. $}
${ $d x y $. $d x z $. $d y u $. $d z u $.
  cv-bl3 $a |- [ ( ( ( ( \ x . ( \ y . ( \ z . p ) ) ) u ) v ) w ) =Df ( ( ( \ y . ( \ z . ( ( \ x . p ) u ) ) ) v ) w ) ] $. $}
${ $d x ph2 $. $d x y $. cv-bap2a $a |- [ ( ( \ x . ( ( ph2 x ) y ) ) z ) =Df ( ( ph2 z ) y ) ] $. $}
${ $d x ph2 $. cv-bap2b $a |- [ ( ( \ x . ( ( ph2 x ) x ) ) z ) =Df ( ( ph2 z ) z ) ] $. $}
${ $d x ph3 $. $d x y $. $d x w $.
  cv-bap3a $a |- [ ( ( \ x . ( ( ( ph3 x ) y ) w ) ) z ) =Df ( ( ( ph3 z ) y ) w ) ] $. $}
${ $d x ph3 $. $d x w $.
  cv-bap3b $a |- [ ( ( \ x . ( ( ( ph3 x ) x ) w ) ) z ) =Df ( ( ( ph3 z ) z ) w ) ] $. $}
${ $d x ph3 $. $d x y $.
  cv-bap3c $a |- [ ( ( \ x . ( ( ( ph3 x ) y ) x ) ) z ) =Df ( ( ( ph3 z ) y ) z ) ] $. $}
${ $d x ph3 $.
  cv-bap3d $a |- [ ( ( \ x . ( ( ( ph3 x ) x ) x ) ) z ) =Df ( ( ( ph3 z ) z ) z ) ] $. $}

$( ==== Part 5. Judgment lemmas, derived from Parts 1 and 4 (proved, not assumed). $)

$( cv-imp: the judgment inside ->, from df-imp, cv-neg, cv-or $)
${
  cv-imp.1 $e |- [ p =Df q ] $.
  cv-imp.2 $e |- [ r =Df s ] $.
  cv-imp $p |- [ ( p -> r ) =Df ( q -> s ) ] $=
    w.p w.r wi w.q wn w.s wo w.q w.s wi w.p w.r wi w.p wn w.r wo w.q wn w.s wo w.p w.r df-imp
    w.p wn w.q wn w.r w.s w.p w.q cv-imp.1 cv-neg cv-imp.2 cv-or cv-trans w.q w.s wi w.q wn w.s
    wo w.q w.s df-imp cv-sym cv-trans $.
$}

$( cv-and: the judgment inside /\, from df-and, cv-neg, cv-or $)
${
  cv-and.1 $e |- [ p =Df q ] $.
  cv-and.2 $e |- [ r =Df s ] $.
  cv-and $p |- [ ( p /\ r ) =Df ( q /\ s ) ] $=
    w.p w.r wa w.q wn w.s wn wo wn w.q w.s wa w.p w.r wa w.p wn w.r wn wo wn w.q wn w.s wn wo
    wn w.p w.r df-and w.p wn w.r wn wo w.q wn w.s wn wo w.p wn w.q wn w.r wn w.s wn w.p w.q
    cv-and.1 cv-neg w.r w.s cv-and.2 cv-neg cv-or cv-neg cv-trans w.q w.s wa w.q wn w.s wn wo
    wn w.q w.s df-and cv-sym cv-trans $.
$}

$( cv-iff: the judgment inside <->, from df-iff, cv-imp, cv-and $)
${
  cv-iff.1 $e |- [ p =Df q ] $.
  cv-iff.2 $e |- [ r =Df s ] $.
  cv-iff $p |- [ ( p <-> r ) =Df ( q <-> s ) ] $=
    w.p w.r wb w.q w.s wi w.s w.q wi wa w.q w.s wb w.p w.r wb w.p w.r wi w.r w.p wi wa w.q w.s
    wi w.s w.q wi wa w.p w.r df-iff w.p w.r wi w.q w.s wi w.r w.p wi w.s w.q wi w.p w.q w.r w.s
    cv-iff.1 cv-iff.2 cv-imp w.r w.s w.p w.q cv-iff.2 cv-iff.1 cv-imp cv-and cv-trans w.q w.s
    wb w.q w.s wi w.s w.q wi wa w.q w.s df-iff cv-sym cv-trans $.
$}

$( bt-imp0: beta through -> (an individual put in), from df-imp, cv-red0, cv-bor0, cv-bneg0 $)
${
  bt-imp0 $p |- [ ( ( \ x . ( p -> q ) ) y ) =Df ( ( ( \ x . p ) y ) -> ( ( \ x . q ) y ) ) ] $=
    v.y w.p w.q wi v.x tlam wap v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wo v.y w.p v.x
    tlam wap v.y w.q v.x tlam wap wi v.y w.p w.q wi v.x tlam wap v.y w.p wn v.x tlam wap v.y
    w.q v.x tlam wap wo v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wo v.y w.p w.q wi v.x tlam
    wap v.y w.p wn w.q wo v.x tlam wap v.y w.p wn v.x tlam wap v.y w.q v.x tlam wap wo w.p w.q
    wi w.p wn w.q wo v.x v.y w.p w.q df-imp cv-red0 w.p wn w.q v.x v.y cv-bor0 cv-trans v.y w.p
    wn v.x tlam wap v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap v.y w.q v.x tlam wap w.p v.x
    v.y cv-bneg0 v.y w.q v.x tlam wap cv-refl cv-or cv-trans v.y w.p v.x tlam wap v.y w.q v.x
    tlam wap wi v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wo v.y w.p v.x tlam wap v.y w.q
    v.x tlam wap df-imp cv-sym cv-trans $.
$}

$( bt-and0: beta through /\ (an individual put in), from df-and, cv-red0, cv-bor0, cv-bneg0 $)
${
  bt-and0 $p |- [ ( ( \ x . ( p /\ q ) ) y ) =Df ( ( ( \ x . p ) y ) /\ ( ( \ x . q ) y ) ) ] $=
    v.y w.p w.q wa v.x tlam wap v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wn wo wn v.y w.p
    v.x tlam wap v.y w.q v.x tlam wap wa v.y w.p w.q wa v.x tlam wap v.y w.p wn w.q wn wo v.x
    tlam wap wn v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wn wo wn v.y w.p w.q wa v.x tlam
    wap v.y w.p wn w.q wn wo wn v.x tlam wap v.y w.p wn w.q wn wo v.x tlam wap wn w.p w.q wa
    w.p wn w.q wn wo wn v.x v.y w.p w.q df-and cv-red0 w.p wn w.q wn wo v.x v.y cv-bneg0
    cv-trans v.y w.p wn w.q wn wo v.x tlam wap v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wn
    wo v.y w.p wn w.q wn wo v.x tlam wap v.y w.p wn v.x tlam wap v.y w.q wn v.x tlam wap wo v.y
    w.p v.x tlam wap wn v.y w.q v.x tlam wap wn wo w.p wn w.q wn v.x v.y cv-bor0 v.y w.p wn v.x
    tlam wap v.y w.p v.x tlam wap wn v.y w.q wn v.x tlam wap v.y w.q v.x tlam wap wn w.p v.x
    v.y cv-bneg0 w.q v.x v.y cv-bneg0 cv-or cv-trans cv-neg cv-trans v.y w.p v.x tlam wap v.y
    w.q v.x tlam wap wa v.y w.p v.x tlam wap wn v.y w.q v.x tlam wap wn wo wn v.y w.p v.x tlam
    wap v.y w.q v.x tlam wap df-and cv-sym cv-trans $.
$}

$( bt-iff0: beta through <-> (an individual put in), from df-iff, cv-red0, bt-imp0, bt-and0 $)
${
  bt-iff0 $p |- [ ( ( \ x . ( p <-> q ) ) y ) =Df ( ( ( \ x . p ) y ) <-> ( ( \ x . q ) y ) ) ] $=
    v.y w.p w.q wb v.x tlam wap v.y w.p v.x tlam wap v.y w.q v.x tlam wap wi v.y w.q v.x tlam
    wap v.y w.p v.x tlam wap wi wa v.y w.p v.x tlam wap v.y w.q v.x tlam wap wb v.y w.p w.q wb
    v.x tlam wap v.y w.p w.q wi v.x tlam wap v.y w.q w.p wi v.x tlam wap wa v.y w.p v.x tlam
    wap v.y w.q v.x tlam wap wi v.y w.q v.x tlam wap v.y w.p v.x tlam wap wi wa v.y w.p w.q wb
    v.x tlam wap v.y w.p w.q wi w.q w.p wi wa v.x tlam wap v.y w.p w.q wi v.x tlam wap v.y w.q
    w.p wi v.x tlam wap wa w.p w.q wb w.p w.q wi w.q w.p wi wa v.x v.y w.p w.q df-iff cv-red0
    w.p w.q wi w.q w.p wi v.x v.y bt-and0 cv-trans v.y w.p w.q wi v.x tlam wap v.y w.p v.x tlam
    wap v.y w.q v.x tlam wap wi v.y w.q w.p wi v.x tlam wap v.y w.q v.x tlam wap v.y w.p v.x
    tlam wap wi w.p w.q v.x v.y bt-imp0 w.q w.p v.x v.y bt-imp0 cv-and cv-trans v.y w.p v.x
    tlam wap v.y w.q v.x tlam wap wb v.y w.p v.x tlam wap v.y w.q v.x tlam wap wi v.y w.q v.x
    tlam wap v.y w.p v.x tlam wap wi wa v.y w.p v.x tlam wap v.y w.q v.x tlam wap df-iff cv-sym
    cv-trans $.
$}

$( bt-imp1: beta through -> (a predicative function put in), as bt-imp0 $)
${
  bt-imp1 $p |- [ ( ( \ x! . ( p -> q ) ) y! ) =Df ( ( ( \ x! . p ) y! ) -> ( ( \ x! . q ) y! ) ) ] $=
    v.y_p w.p w.q wi v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p
    tlam-p1 wap-p1 wo v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wi v.y_p
    w.p w.q wi v.x_p tlam-p1 wap-p1 v.y_p w.p wn v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1
    wap-p1 wo v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p tlam-p1 wap-p1 wo v.y_p w.p w.q
    wi v.x_p tlam-p1 wap-p1 v.y_p w.p wn w.q wo v.x_p tlam-p1 wap-p1 v.y_p w.p wn v.x_p tlam-p1
    wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wo w.p w.q wi w.p wn w.q wo v.x_p v.y_p w.p w.q
    df-imp cv-red1 w.p wn w.q v.x_p v.y_p cv-bor1 cv-trans v.y_p w.p wn v.x_p tlam-p1 wap-p1
    v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1
    wap-p1 w.p v.x_p v.y_p cv-bneg1 v.y_p w.q v.x_p tlam-p1 wap-p1 cv-refl cv-or cv-trans v.y_p
    w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wi v.y_p w.p v.x_p tlam-p1 wap-p1
    wn v.y_p w.q v.x_p tlam-p1 wap-p1 wo v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1
    wap-p1 df-imp cv-sym cv-trans $.
$}

$( bt-and1: beta through /\ (a predicative function put in), as bt-and0 $)
${
  bt-and1 $p |- [ ( ( \ x! . ( p /\ q ) ) y! ) =Df ( ( ( \ x! . p ) y! ) /\ ( ( \ x! . q ) y! ) ) ] $=
    v.y_p w.p w.q wa v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p
    tlam-p1 wap-p1 wn wo wn v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wa
    v.y_p w.p w.q wa v.x_p tlam-p1 wap-p1 v.y_p w.p wn w.q wn wo v.x_p tlam-p1 wap-p1 wn v.y_p
    w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p tlam-p1 wap-p1 wn wo wn v.y_p w.p w.q wa v.x_p
    tlam-p1 wap-p1 v.y_p w.p wn w.q wn wo wn v.x_p tlam-p1 wap-p1 v.y_p w.p wn w.q wn wo v.x_p
    tlam-p1 wap-p1 wn w.p w.q wa w.p wn w.q wn wo wn v.x_p v.y_p w.p w.q df-and cv-red1 w.p wn
    w.q wn wo v.x_p v.y_p cv-bneg1 cv-trans v.y_p w.p wn w.q wn wo v.x_p tlam-p1 wap-p1 v.y_p
    w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p tlam-p1 wap-p1 wn wo v.y_p w.p wn w.q wn wo
    v.x_p tlam-p1 wap-p1 v.y_p w.p wn v.x_p tlam-p1 wap-p1 v.y_p w.q wn v.x_p tlam-p1 wap-p1 wo
    v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p tlam-p1 wap-p1 wn wo w.p wn w.q wn v.x_p
    v.y_p cv-bor1 v.y_p w.p wn v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q
    wn v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wn w.p v.x_p v.y_p cv-bneg1 w.q
    v.x_p v.y_p cv-bneg1 cv-or cv-trans cv-neg cv-trans v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p
    w.q v.x_p tlam-p1 wap-p1 wa v.y_p w.p v.x_p tlam-p1 wap-p1 wn v.y_p w.q v.x_p tlam-p1
    wap-p1 wn wo wn v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 df-and cv-sym
    cv-trans $.
$}

$( bt-iff1: beta through <-> (a predicative function put in), as bt-iff0 $)
${
  bt-iff1 $p |- [ ( ( \ x! . ( p <-> q ) ) y! ) =Df ( ( ( \ x! . p ) y! ) <-> ( ( \ x! . q ) y! ) ) ] $=
    v.y_p w.p w.q wb v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p
    tlam-p1 wap-p1 wi v.y_p w.q v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 wi wa v.y_p
    w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wb v.y_p w.p w.q wb v.x_p tlam-p1
    wap-p1 v.y_p w.p w.q wi v.x_p tlam-p1 wap-p1 v.y_p w.q w.p wi v.x_p tlam-p1 wap-p1 wa v.y_p
    w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wi v.y_p w.q v.x_p tlam-p1 wap-p1
    v.y_p w.p v.x_p tlam-p1 wap-p1 wi wa v.y_p w.p w.q wb v.x_p tlam-p1 wap-p1 v.y_p w.p w.q wi
    w.q w.p wi wa v.x_p tlam-p1 wap-p1 v.y_p w.p w.q wi v.x_p tlam-p1 wap-p1 v.y_p w.q w.p wi
    v.x_p tlam-p1 wap-p1 wa w.p w.q wb w.p w.q wi w.q w.p wi wa v.x_p v.y_p w.p w.q df-iff
    cv-red1 w.p w.q wi w.q w.p wi v.x_p v.y_p bt-and1 cv-trans v.y_p w.p w.q wi v.x_p tlam-p1
    wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wi v.y_p w.q w.p wi
    v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 wi w.p
    w.q v.x_p v.y_p bt-imp1 w.q w.p v.x_p v.y_p bt-imp1 cv-and cv-trans v.y_p w.p v.x_p tlam-p1
    wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 wb v.y_p w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p
    tlam-p1 wap-p1 wi v.y_p w.q v.x_p tlam-p1 wap-p1 v.y_p w.p v.x_p tlam-p1 wap-p1 wi wa v.y_p
    w.p v.x_p tlam-p1 wap-p1 v.y_p w.q v.x_p tlam-p1 wap-p1 df-iff cv-sym cv-trans $.
$}

$( ==== Part 6. The theorems of *9-*13.101 at their types, each written from its Lean proof term by scripts/pm_mm/ramified_writer.py 0.2.0, under design choices not decided yet. Its statement, hypotheses and $d are Lean's (checked by scripts/pm_mm/pm_ramified.py against RamifiedBase.lean); its proof cites the base, pm.mm's theorems and the theorems above it. Variables first: names Lean's binders use that the base lacks, and spares. $)
$v e f ep fp th2 m n o d g l va vb vc vd ve vf m! n! o! h! k! va! vb! vc! vd! $.
v.e $f wff e $.
v.f $f wff f $.
v.ep $f wff ep $.
v.fp $f wff fp $.
v.th2 $f ab00 th2 $.
v.m $f ind m $.
v.n $f ind n $.
v.o $f ind o $.
v.d $f ind d $.
v.g $f ind g $.
v.l $f ind l $.
v.va $f ind va $.
v.vb $f ind vb $.
v.vc $f ind vc $.
v.vd $f ind vd $.
v.ve $f ind ve $.
v.vf $f ind vf $.
v.m_p $f p1 m! $.
v.n_p $f p1 n! $.
v.o_p $f p1 o! $.
v.h_p $f p1 h! $.
v.k_p $f p1 k! $.
v.va_p $f p1 va! $.
v.vb_p $f p1 vb! $.
v.vc_p $f p1 vc! $.
v.vd_p $f p1 vd! $.

$( q10_1: PM *10.1, Vol. I (1910) p. 145; Lean PM.q10_1 at ind. $)
${
  q10_1 $p |- ( ( all ph ) -> ( ph y ) ) $=
    ( ax-10.1 )
    ABC $.
$}

$( q10_24: PM *10.24, Vol. I (1910) p. 149; Lean PM.q10_24 at ind. $)
${
  $d ph x $.
  q10_24 $p |- ( ( ph y ) -> ( ex ph ) ) $=
    ( v.x wap wn tlam wall wi wex q10_1 cv-refl cv-bneg0 cv-bap0 cv-neg cv-trans cv-imp cv-mp
    t2_03 df-ex cv-sym ax-mp )
    CBDZECFZGZABDZEZHZUEBIZHZUDAUCDZHUGAUCJUDUDUJUFUDKUJAUBCFDZEUFUBCALUKUECABMNOPQUGUEUDEZHZHUGUIHU
    DUERUGUGUMUIUGKUEUEULUHUEKUHULCBSTPPQUA $.
$}

$( q9_1: PM *9.1, Vol. I (1910) p. 136; Lean PM.q9_1 at ind. $)
${
  q9_1 $p |- ( ( ph x ) -> ( ex ph ) ) $=
    ( q10_24 )
    ABC $.
$}

$( qandI: a lemma of the Lean repository; Lean PM.qandI at formulas only. $)
${
  qandI.1 $e |- a $.
  qandI.2 $e |- b $.
  qandI $p |- ( a /\ b ) $=
    ( wa wi t3_2 ax-mp )
    BABEZDABIFCABGHH $.
$}

$( q9_11: PM *9.11, Vol. I (1910) p. 136; Lean PM.q9_11 at ind. $)
${
  q9_11 $p |- ( ( ( ph x ) \/ ( ph y ) ) -> ( ex ph ) ) $=
    ( wap wex wi wa wo q9_1 qandI t3_44 ax-mp )
    ACDZCEZFZBCDZNFZGMPHNFOQACIBCIJNMPKL $.
$}

$( q9_12: PM *9.12, Vol. I (1910) p. 137; Lean PM.q9_12 at formulas only. $)
${
  q9_12.1 $e |- p $.
  q9_12.2 $e |- ( p -> q ) $.
  q9_12 $p |- q $=
    ( ax-mp )
    ABCDE $.
$}

$( q9_13: PM *9.13, Vol. I (1910) p. 138; Lean PM.q9_13 at ind. $)
${
  $d ph y $.
  q9_13.1 $e |- ( ph y ) $.
  q9_13 $p |- ( all ph ) $=
    ( ax-10.11 )
    ABCD $.
$}

$( q9_2: PM *9.2, Vol. I (1910) p. 138; Lean PM.q9_2 at ind. $)
${
  q9_2 $p |- ( ( all ph ) -> ( ph y ) ) $=
    ( q10_1 )
    ABC $.
$}

$( q10_11: PM *10.11, Vol. I (1910) p. 145; Lean PM.q10_11 at ind. $)
${
  $d ph y $.
  q10_11.1 $e |- ( ph y ) $.
  q10_11 $p |- ( all ph ) $=
    ( ax-10.11 )
    ABCD $.
$}

$( q10_12: PM *10.12, Vol. I (1910) p. 146; Lean PM.q10_12 at ind. $)
${
  $d p x $.
  $d ph x $.
  q10_12 $p |- ( ( all ( \ x . ( p \/ ( ph x ) ) ) ) -> ( p \/ ( all ph ) ) ) $=
    ( ax-10.12 )
    ABCD $.
$}

$( qiffI: a lemma of the Lean repository; Lean PM.qiffI at formulas only. $)
${
  qiffI.1 $e |- ( a -> b ) $.
  qiffI.2 $e |- ( b -> a ) $.
  qiffI $p |- ( a <-> b ) $=
    ( wi wa wb qandI wn wo df-and cv-sym df-iff cv-trans cv-mp )
    ABEZBAEZFZABGZPQCDHRPIQIJIZSPQKZTRSRTUALSRABMLNNO $.
$}

$( q10_2: PM *10.2, Vol. I (1910) p. 147; Lean PM.q10_2 at ind. $)
${
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d v y $.
  $d x y $.
  q10_2 $p |- ( ( all ( \ x . ( p \/ ( ph x ) ) ) ) <-> ( p \/ ( all ph ) ) ) $=
    ( wap wo tlam wall q10_12 v.y wi v.v q10_1 ax-sum ax-mp bt-imp0 cv-bvac0 cv-bor0 cv-bap0
    cv-or cv-trans cv-imp cv-sym cv-mp q10_11 wn cv-refl df-imp cv-all0 cv-cbv0 qiffI )
    ABCDZEZBFZGZACGZEZABCHUPAICDZEZIFZGZJZUPUNJUPURJZIFZGZVAKVCUPAKCDZEZJZKVCDZUOVEJVGKCLAUOVEMNVHVG
    VHKUPIFZDZKUSDZJVGUPURIKOVJUPVKVFUPIKPVKKAIFZDZKUQIFZDZEVFAUQIKQVMAVOVEAIKPIKCRSTUATUBUCUDUPUEZB
    USDZEZBFGZVPUTEZJVDVAJVPBUSHVSVDVTVAVSUPULJZBFGZVDVRWABVRVPULEZWAVPVPVQULVPUFVQBVLDZBVNDZEULAUQI
    BQWDAWEUKAIBPIBCRSTZSWAWCUPULUGUBTUHVDWBVBWAIBBVCDBVIDZVQJWAUPURIBOWGUPVQULUPIBPWFUATUIUBTVAVTUP
    UTUGUBUAUCNUPUPUTUNUPUFUNUTULURBIIUMDIABFDZIUKBFDZEURAUKBIQWHAWIUQABIPBICRSTUIUBUAUCUJ $.
$}

$( q10_21: PM *10.21, Vol. I (1910) p. 147; Lean PM.q10_21 at ind. $)
${
  $d p x $.
  $d ph x $.
  q10_21 $p |- ( ( all ( \ x . ( p -> ( ph x ) ) ) ) <-> ( p -> ( all ph ) ) ) $=
    ( wn wap wo tlam wall wb wi q10_2 df-imp cv-sym cv-all0 cv-iff cv-mp )
    ADZBCEZFZBGHZQCHZFZIARJZBGHZAUAJZIQBCKTUDUBUESUCBUCSARLMNUEUBAUALMOP $.
$}

$( qiffMp: a lemma of the Lean repository; Lean PM.qiffMp at formulas only. $)
${
  qiffMp.1 $e |- ( a <-> b ) $.
  qiffMp $p |- ( a -> b ) $=
    ( wb wi wa t3_26 wn wo df-and cv-sym df-iff cv-trans cv-refl cv-imp cv-mp ax-mp )
    ABDZABEZCSBAEZFZSERSESTGUARSSUASHTHIHZRSTJZUBUARUAUBUCKRUAABLKMMSNOPQ $.
$}

$( q10_11_21: a lemma of the Lean repository; Lean PM.q10_11_21 at ind. $)
${
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d v y $.
  $d x y $.
  q10_11_21.1 $e |- ( p -> ( ph y ) ) $.
  q10_11_21 $p |- ( p -> ( all ph ) ) $=
    ( wap wi tlam wall v.v bt-imp0 cv-bvac0 cv-bap0 cv-imp cv-trans cv-sym cv-mp q10_11 cv-cbv0
    v.x wb q10_21 cv-refl cv-iff qiffMp ax-mp )
    ABCEZFZBGZHZACHFZAICEZFZIGZHZUIBUMUGBUMEZDUOUGUOBAIGEZBUKIGEZFUGAUKIBJUPAUQUFAIBKIBCLMNOPQUIUNUG
    ULBIIUHEIABGZEZIUFBGZEZFULAUFBIJUSAVAUKABIKBICLMNROPUIUJASCEZFZSGHZUJTUIUJTASCUAVDUIUJUJUIVDUGVC
    BSSUHESUREZSUTEZFVCAUFBSJVEAVFVBABSKBSCLMNROUJUBUCPUDUE $.
$}

$( q10_13: PM *10.13, Vol. I (1910) p. 146; Lean PM.q10_13 at formulas only. $)
${
  q10_13.1 $e |- a $.
  q10_13.2 $e |- b $.
  q10_13 $p |- ( a /\ b ) $=
    ( wa wi wn wo t2_11 cv-refl df-and cv-sym cv-or cv-mp t2_32 df-imp cv-trans cv-imp ax-mp )
    BABEZDABTFZCAGZBGZHZTHZAUAFZUDUDGZHUEUDIUDUDUGTUDJTUGABKLMNUEUBUCTHZHZFUEUFFUBUCTOUEUEUIUFUEJUIU
    BUAHZUFUBUBUHUAUBJUAUHBTPLMUFUJAUAPLQRNSSS $.
$}

$( q10_14: PM *10.14, Vol. I (1910) p. 146; Lean PM.q10_14 at ind. $)
${
  q10_14 $p |- ( ( ( all ph ) /\ ( all ps ) ) -> ( ( ph y ) /\ ( ps y ) ) ) $=
    ( wall wap wi wa q10_1 q10_13 t3_47 ax-mp )
    BDZABEZFZCDZACEZFZGLOGMPGFNQABHACHILOMPJK $.
$}

$( qsyl: a lemma of the Lean repository; Lean PM.qsyl at formulas only. $)
${
  qsyl.1 $e |- ( a -> b ) $.
  qsyl.2 $e |- ( b -> c ) $.
  qsyl $p |- ( a -> c ) $=
    ( wi t2_05 ax-mp )
    ABFZACFZDBCFIJFEABCGHH $.
$}

$( q10_27: PM *10.27, Vol. I (1910) p. 149; Lean PM.q10_27 at ind. $)
${
  $d ph v $.
  $d ph z $.
  $d ps v $.
  $d ps z $.
  q10_27 $p |- ( ( fimp ph ps ) -> ( ( all ph ) -> ( all ps ) ) ) $=
    ( wfimp wall wa wi v.v wap v.z tlam q10_14 df-fimp cv-sym cv-refl cv-and bt-imp0 cv-bap0
    cv-imp cv-trans cv-mp t3_22 qsyl t3_35 q10_11_21 t3_3 ax-mp )
    ABCZADZEZBDZFUGUHUJFFUIGBUIGAHZUKGBHZFZEZULUIUMUKEZUNIAHZIBHZFIJZDZUHEZGURHZUKEZFUIUOFGURAKUTUIV
    BUOUSUGUHUHUGUSIABLMUHNOVAUMUKUKVAGUPIJHZGUQIJHZFUMUPUQIGPVCUKVDULIGAQIGBQRSUKNORTUMUKUAUBUKULUC
    UBUDUGUHUJUEUF $.
$}

$( q9_21: PM *9.21, Vol. I (1910) p. 139; Lean PM.q9_21 at ind. $)
${
  q9_21 $p |- ( ( fimp ph ps ) -> ( ( all ph ) -> ( all ps ) ) ) $=
    ( q10_27 )
    ABC $.
$}

$( q10_28: PM *10.28, Vol. I (1910) p. 150; Lean PM.q10_28 at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps v $.
  $d ps x $.
  $d ps y $.
  $d v y $.
  $d x y $.
  q10_28 $p |- ( ( fimp ph ps ) -> ( ( ex ph ) -> ( ex ps ) ) ) $=
    ( wfimp v.y wap wn tlam wall wi wex v.v v.x q10_1 df-fimp cv-sym bt-imp0 cv-bap0 cv-imp
    cv-trans cv-mp t2_16 qsyl cv-refl cv-bneg0 cv-neg q10_11_21 q10_27 cv-all0 cv-cbv0 df-ex )
    ABCZDBEZFZDGZHZDAEZFZDGZHZIZAJZBJZIZUKUMUQIZDGZHZUTUKKVEUKKBEZFZKAEZFZIZIUKKVEEZIUKVIVGIZVKLAEZL
    BEZILGZHZKVPEZIUKVMIKVPMVQUKVRVMUKVQLABNOVRKVNLGEZKVOLGEZIVMVNVOLKPVSVIVTVGLKAQLKBQRSRTVIVGUAUBU
    KUKVKVLUKUCVLVKVLKUNEZKUREZIVKUMUQDKPWAVHWBVJWAKULDGZEZFVHULDKUDWDVGDKBQUESWBKUPDGZEZFVJUPDKUDWF
    VIDKAQUESRSORTUFUNURCZUTIVFUTIUNURUGWGVFUTUTWGLUNEZLUREZIZLGHZVFLUNURNWKVOFZVNFZIZLGHZVFWJWNLWHW
    LWIWMWHLWCEZFWLULDLUDWPVODLBQUESWILWEEZFWMUPDLUDWQVNDLAQUESRZUHVFWOVDWNDLLVEEWJWNUMUQDLPWRSUIOSS
    UTUCZRTUBUTUSFZUOFZIZIUTVCIUOUSUAUTUTXBVCWSWTVAXAVBVAWTDAUJOVBXADBUJORRTUB $.
$}

$( q9_22: PM *9.22, Vol. I (1910) p. 139; Lean PM.q9_22 at ind. $)
${
  q9_22 $p |- ( ( fimp ph ps ) -> ( ( ex ph ) -> ( ex ps ) ) ) $=
    ( q10_28 )
    ABC $.
$}

$( q9_23: PM *9.23, Vol. I (1910) p. 140; Lean PM.q9_23 at ind. $)
${
  q9_23 $p |- ( ( all ph ) -> ( all ph ) ) $=
    ( wall t2_08 )
    ABC $.
$}

$( q9_24: PM *9.24, Vol. I (1910) p. 140; Lean PM.q9_24 at ind. $)
${
  q9_24 $p |- ( ( ex ph ) -> ( ex ph ) ) $=
    ( wex t2_08 )
    ABC $.
$}

$( q9_25: PM *9.25, Vol. I (1910) p. 140; Lean PM.q9_25 at ind. $)
${
  $d p x $.
  $d ph x $.
  q9_25 $p |- ( ( all ( \ x . ( p \/ ( ph x ) ) ) ) -> ( p \/ ( all ph ) ) ) $=
    ( q10_12 )
    ABCD $.
$}

$( q10_22: PM *10.22, Vol. I (1910) p. 147; Lean PM.q10_22 at ind. $)
${
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d t x $.
  $d u x $.
  $d v x $.
  q10_22 $p |- ( ( all ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ) <-> ( ( all ph ) /\ ( all ps ) ) ) $=
    ( wap wa tlam wall wi v.v q10_1 cv-refl bt-and0 cv-bap0 cv-and cv-trans cv-imp cv-mp t3_26
    qsyl q10_11_21 v.u t3_27 qandI t3_43 ax-mp v.t q10_14 cv-sym qiffI )
    ABDZACDZEAFZGZBGZCGZEZUMUNHZUMUOHZEUMUPHUQURUMIBUMIBDZICDZEZUSUMIULDZHUMVAHIULJUMUMVBVAUMKZVBIUJ
    AFZDZIUKAFZDZEVAUJUKAILVEUSVGUTAIBMAICMNOPQUSUTRSTUMUACUMUABDZUACDZEZVIUMUAULDZHUMVJHUAULJUMUMVK
    VJVCVKUAVDDZUAVFDZEVJUJUKAUALVLVHVMVIAUABMAUACMNOPQVHVIUBSTUCUMUNUOUDUEUPUFULUPUFBDZUFCDZEZHUPUF
    ULDZHUFBCUGUPUPVPVQUPKVQVPVQUFVDDZUFVFDZEVPUJUKAUFLVRVNVSVOAUFBMAUFCMNOUHPQTUI $.
$}

$( qiffMpr: a lemma of the Lean repository; Lean PM.qiffMpr at formulas only. $)
${
  qiffMpr.1 $e |- ( a <-> b ) $.
  qiffMpr $p |- ( b -> a ) $=
    ( wb wi wa t3_27 wn wo df-and cv-sym df-iff cv-trans cv-refl cv-imp cv-mp ax-mp )
    ABDZBAEZCABEZSFZSERSETSGUARSSUATHSHIHZRTSJZUBUARUAUBUCKRUAABLKMMSNOPQ $.
$}

$( qiffSymm: a lemma of the Lean repository; Lean PM.qiffSymm at formulas only. $)
${
  qiffSymm.1 $e |- ( a <-> b ) $.
  qiffSymm $p |- ( b <-> a ) $=
    ( qiffMpr qiffMp qiffI )
    BAABCDABCEF $.
$}

$( qiffTrans: a lemma of the Lean repository; Lean PM.qiffTrans at formulas only. $)
${
  qiffTrans.1 $e |- ( a <-> b ) $.
  qiffTrans.2 $e |- ( b <-> c ) $.
  qiffTrans $p |- ( a <-> c ) $=
    ( qiffMp qsyl qiffMpr qiffI )
    ACABCABDFBCEFGCBABCEHABDHGI $.
$}

$( q10_23: PM *10.23, Vol. I (1910) p. 148; Lean PM.q10_23 at ind. $)
${
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d t x $.
  $d u x $.
  $d v x $.
  $d x y $.
  q10_23 $p |- ( ( all ( \ x . ( ( ph x ) -> p ) ) ) <-> ( ( ex ph ) -> p ) ) $=
    ( wap wi tlam wall wex wn v.v v.y q10_1 cv-refl bt-imp0 cv-bap0 cv-bvac0 cv-imp cv-trans
    cv-mp t2_16 qsyl cv-cbv0 cv-sym cv-bneg0 cv-neg q10_11_21 t2_15 v.t df-ex qiffI wb q10_21
    cv-all0 cv-iff qiffSymm qiffTrans qiffMpr v.u qiffMp t2_17 )
    BCDZAEZBFZGZCHZAEZVDAIZVAIZEZBFZGZVFVDJVJKCDZAEZKFZGZVGJCDZIZEZEVDJVJDZEVOVPAEZVRVOJVNDZEVOVTEJV
    NLVOVOWAVTVOMWAJVLKFZDZJAKFDZEVTVLAKJNWCVPWDAKJCOAKJPQRQSVPATUAVOVDVRVSVDVOVBVMBKKVCDKVABFZDZKAB
    FZDZEVMVAABKNWFVLWHABKCOABKPQRUBUCVSVRVSJVGBFDZJVHBFZDZEVRVGVHBJNWIVGWKVQVGBJPWKJWEDZIVQVABJUDWL
    VPBJCOUERZQRUCQSUFVFVKVFVGWJGZEZVKVFWOWNIZAEZWOEVFWOEWNAUGWQVFWOWOWPVEAAWPUHCDZIZUHFZGZIZVEWNXAX
    AWNWSVHUHBBWTDBWRUHFDZIVHWRUHBUDXCVAUHBCOUERUBUCUEVEXBUHCUIUCRAMZQZWOMZQSWOWQEWOVFEAWNUGWOWOWQVF
    XFXEQSUJVKWOVGBVQJFZDZEZBFGZVGXGGZEZUKVKWOUKVGBXGULXJVKXLWOXIVIBVGVGXHVHVGMZXHBVPJFDZIVHVPJBUDXN
    VAJBCOUERQUMVGVGXKWNXMWNXKVHVQBJWMUBUCQUNSUOUPUQUAVFURVCVFURCDZAEZEVFURVCDZEVFVGXOIZEZXPVFVGVLIZ
    EZKFZGZXSVFYCVFVGXTKFZGZEZYCVFYFYEIZAEZYFEVFYFEYEAUGYHVFYFYFYGVEAAVEYGKCUIUCXDQZYFMZQSYFYHEYFVFE
    AYEUGYFYFYHVFYJYIQSUJYCYFVGBYDDZEZBFGZYFUKYCYFUKVGBYDULYMYCYFYFYMVKYCYLVIBVGVGYKVHXMYKBWBDZIVHVL
    KBUDYNVAKBCOUERZQUMYCVKYAVIKBBYBDBVGKFZDZYKEVIVGXTKBNYQVGYKVHVGKBPYOQRUBUCRYJUNSUOUPUSYCURYBDZEY
    CXSEURYBLYCYCYRXSYCMYRURYPDZURYDDZEXSVGXTKURNYSVGYTXRVGKURPYTURWBDZIXRVLKURUDUUAXOKURCOUERQRQSUA
    XOAUTUAVFVFXPXQVFMXQXPXQURWEDZURWGDZEXPVAABURNUUBXOUUCABURCOABURPQRUCQSUFUJ $.
$}

$( q10_25: PM *10.25, Vol. I (1910) p. 149; Lean PM.q10_25 at ind. $)
${
  q10_25 $p |- ( ( all ph ) -> ( ex ph ) ) $=
    ( wall v.y wap wex q10_1 q10_24 qsyl )
    ABCADAECAFCAGH $.
$}

$( q10_251: PM *10.251, Vol. I (1910) p. 149; Lean PM.q10_251 at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d v x $.
  q10_251 $p |- ( ( all ( \ x . -. ( ph x ) ) ) -> -. ( all ph ) ) $=
    ( wall wex wi wap wn tlam q10_25 t2_03 cv-refl v.v cv-bneg0 cv-bap0 cv-neg cv-trans cv-cbv0
    cv-sym df-ex cv-imp cv-mp ax-mp )
    BCZBDZEZABFZGZAHCZUCGEZBIUCUHGZEZUIEUEUIEUCUHJUKUEUIUIUCUCUJUDUCKUJLBFZGZLHZCZGZUDUHUOUOUHUMUGLA
    AUNFAULLHFZGUGULLAMUQUFLABNOPQROUDUPLBSRPTUIKTUAUB $.
$}

$( q10_252: PM *10.252, Vol. I (1910) p. 149; Lean PM.q10_252 at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d v x $.
  q10_252 $p |- ( -. ( ex ph ) <-> ( all ( \ x . -. ( ph x ) ) ) ) $=
    ( wap wn tlam wall wex wb t4_13 cv-refl v.v cv-bneg0 cv-bap0 cv-neg cv-trans cv-cbv0 cv-sym
    df-ex cv-iff cv-mp qiffSymm )
    ABCZDZAEFZBGZDZUDUDDZDZHUDUFHUDIUDUDUHUFUDJUGUEUGKBCZDZKEZFZDZUEUDULULUDUJUCKAAUKCAUIKECZDUCUIKA
    LUNUBKABMNOPQNUEUMKBRQONSTUA $.
$}

$( q10_253: PM *10.253, Vol. I (1910) p. 149; Lean PM.q10_253 at ind. $)
${
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d u y $.
  $d v y $.
  $d x y $.
  q10_253 $p |- ( -. ( all ph ) <-> ( ex ( \ x . -. ( ph x ) ) ) ) $=
    ( wall wn wap tlam wex v.y wi v.v q10_1 cv-refl cv-bneg0 cv-bap0 cv-neg cv-trans cv-imp
    cv-mp t2_14 qsyl q10_11_21 t2_16 cv-sym cv-all0 df-ex ax-mp v.u t2_12 qiffI )
    BCZDZABEZDAFZGZHBEZDZDZHFZCZUJIZUKUNIZUSJBUSJBEZDZDZVBUSJUREZIUSVDIJURKUSUSVEVDUSLVEJUPHFZEZDVDU
    PHJMVGVCVGJUOHFZEZDVCUOHJMVIVBHJBNOPOPQRVBSTUAUTUKUSDZIZIUTVAIUSUJUBUTUTVKVAUTLUKUKVJUNUKLZVJHUM
    EZDZHFCZDZUNUSVOUQVNHUPVMVMUPVMHULAFEZDUPULAHMVQUOAHBNOPUCOUDOUNVPHUMUEUCPZQQRUFUJUSIZUNUKIZUJUG
    URUJUGBEZDZDZIUJUGUREZIUJWAWCUGBKWAUHTUJUJWCWDUJLWDWCWDUGVFEZDWCUPHUGMWEWBWEUGVHEZDWBUOHUGMWFWAH
    UGBNOPOPUCQRUAVSVJUKIZIVSVTIUJUSUBVSVSWGVTVSLVJUNUKUKVRVLQQRUFUI $.
$}

$( q10_26: PM *10.26, Vol. I (1910) p. 149; Lean PM.q10_26 at ind. $)
${
  $d ph z $.
  $d ps z $.
  q10_26 $p |- ( ( ( fimp ph ps ) /\ ( ph x ) ) -> ( ps x ) ) $=
    ( v.z wap wi tlam wall wfimp wa q10_1 cv-refl bt-imp0 cv-bap0 cv-imp cv-trans cv-mp t3_31
    df-fimp ax-mp )
    DBEZDCEZFDGZHZABEZACEZFZFZBCIZUEJUFFZUDAUCEZFUHAUCKUDUDUKUGUDLUKAUADGEZAUBDGEZFUGUAUBDAMULUEUMUF
    DABNDACNOPOQUIUGFZUJFUHUJFUIUEUFRUNUHUJUJUIUDUGUGDBCSUGLOUJLOQT $.
$}

$( q10_271: PM *10.271, Vol. I (1910) p. 150; Lean PM.q10_271 at ind. $)
${
  $d ph x $.
  $d ph z $.
  $d ps x $.
  $d ps z $.
  $d x z $.
  q10_271 $p |- ( ( fiff ph ps ) -> ( ( all ph ) <-> ( all ps ) ) ) $=
    ( wfiff wall wi wa wb v.z wap tlam v.x q10_22 bt-imp0 cv-bap0 cv-imp cv-trans cv-and
    cv-all0 cv-refl cv-iff cv-mp qiffMp wn wo df-and cv-sym df-iff df-fiff t3_26 qsyl wfimp
    q10_27 df-fimp t3_27 qandI t3_43 ax-mp )
    ABCZADZBDZEZEZURUTUSEZEZFZURUSUTGZEZVBVDURHAIZHBIZEHJZDZVAURVKVIVHEHJZDZFZVKKAIZKBIZEZVPVOEZFZKJ
    DZVNEURVNEVTVNKVJIZKVLIZFZKJDZVNGVTVNGKVJVLLWDVTVNVNWCVSKWAVQWBVRWAKVHHJIZKVIHJIZEVQVHVIHKMWEVOW
    FVPHKANZHKBNZOPWBWFWEEVRVIVHHKMWFVPWEVOWHWGOPQRVNSZTUAUBVTURVNVNVTVOVPGZKJDZURVSWJKVSVQUCVRUCUDU
    CZWJVQVRUEZWLVSWJVSWLWMUFWJVSVOVPUGUFPPRURWKKABUHUFPWIOUAZVKVMUIUJABUKZVAEVKVAEABULWOVKVAVAHABUM
    VASOUAUJURVMVCURVNVMWNVKVMUNUJBAUKZVCEVMVCEBAULWPVMVCVCHBAUMVCSOUAUJUOVEURVAVCFZEZEVEVGEURVAVCUP
    VEVEWRVGVESURURWQVFURSWQVAUCVCUCUDUCZVFVAVCUEZWSWQVFWQWSWTUFVFWQUSUTUGUFPPOOUAUQ $.
$}

$( q10_281: PM *10.281, Vol. I (1910) p. 150; Lean PM.q10_281 at ind. $)
${
  $d ph x $.
  $d ph z $.
  $d ps x $.
  $d ps z $.
  $d x z $.
  q10_281 $p |- ( ( fiff ph ps ) -> ( ( ex ph ) <-> ( ex ps ) ) ) $=
    ( v.x wap wi wa tlam wall wex wfiff wb v.z q10_22 bt-imp0 cv-bap0 cv-imp cv-trans cv-and
    cv-all0 cv-refl cv-iff cv-mp qiffMp t3_26 qsyl wfimp q10_28 df-fimp t3_27 qandI t3_43 wn wo
    df-and cv-sym df-iff df-fiff ax-mp )
    CADZCBDZEZUTUSEZFZCGHZAIZBIZEZEZVDVFVEEZEZFZABJZVEVFKZEZVHVJVDLADZLBDZELGZHZVGVDVRVPVOELGZHZFZVR
    VDWACVQDZCVSDZFZCGHZWAKVDWAKCVQVSMWEVDWAWAWDVCCWBVAWCVBWBCVOLGDZCVPLGDZEVAVOVPLCNWFUSWGUTLCAOZLC
    BOZPQWCWGWFEVBVPVOLCNWGUTWFUSWIWHPQRSWATUAUBUCZVRVTUDUEABUFZVGEVRVGEABUGWKVRVGVGLABUHVGTPUBUEVDV
    TVIVDWAVTWJVRVTUIUEBAUFZVIEVTVIEBAUGWLVTVIVILBAUHVITPUBUEUJVKVDVGVIFZEZEVKVNEVDVGVIUKVKVKWNVNVKT
    VDVLWMVMVDUSUTKZCGHZVLVCWOCVCVAULVBULUMULZWOVAVBUNZWQVCWOVCWQWRUOWOVCUSUTUPUOQQSVLWPCABUQUOQWMVG
    ULVIULUMULZVMVGVIUNZWSWMVMWMWSWTUOVMWMVEVFUPUOQQPPUBUR $.
$}

$( q10_11_271: a lemma of the Lean repository; Lean PM.q10_11_271 at ind. $)
${
  $d ph x $.
  $d ph y $.
  $d ps x $.
  $d ps y $.
  $d x y $.
  q10_11_271.1 $e |- ( ( ph x ) <-> ( ps x ) ) $.
  q10_11_271 $p |- ( ( all ph ) <-> ( all ps ) ) $=
    ( v.y wap wb tlam wall bt-iff0 cv-bap0 cv-iff cv-trans cv-sym cv-mp q10_11 wfiff wi q10_271
    df-fiff cv-refl cv-imp ax-mp )
    EBFZECFZGEHZIZBICIGZAUFABFZACFZGZAUFFZDULUKULAUDEHFZAUEEHFZGUKUDUEEAJUMUIUNUJEABKEACKLMNOPBCQZUH
    RUGUHRBCSUOUGUHUHEBCTUHUAUBOUC $.
$}

$( q10_29: PM *10.29, Vol. I (1910) p. 150; Lean PM.q10_29 at ind. $)
${
  $d ch v $.
  $d ch x $.
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_29 $p |- ( ( ( fimp ph ps ) /\ ( fimp ph ch ) ) <-> ( all ( \ x . ( ( ph x ) -> ( ( ps x ) /\ ( ch x ) ) ) ) ) ) $=
    ( wfimp wa wap wi tlam wall v.v wb q10_22 bt-imp0 cv-bap0 cv-imp cv-trans cv-and cv-all0
    df-fimp cv-sym cv-iff cv-mp qiffSymm t4_76 bt-and0 q10_11_271 qiffTrans )
    BCEZBDEZFZABGZACGZHZULADGZHZFZAIZJZULUMUOFZHAIZJUSUKAKBGZKCGZHZKIZGZAVBKDGZHZKIZGZFZAIJZVEJZVIJZ
    FZLUSUKLAVEVIMVLUSVOUKVKUQAVFUNVJUPVFAVBKIGZAVCKIGZHUNVBVCKANVPULVQUMKABOZKACOPQVJVPAVGKIGZHUPVB
    VGKANVPULVSUOVRKADOPQRSVMUIVNUJUIVMKBCTUAUJVNKBDTUARUBUCUDKURVAVDVHFZVBVCVGFZHZLKURGZKVAGZLVBVCV
    GUEVTWCWBWDWCVTWCKUNAIGZKUPAIGZFVTUNUPAKUFWEVDWFVHWEKULAIGZKUMAIGZHVDULUMAKNWGVBWHVCAKBOZAKCOZPQ
    WFWGKUOAIGZHVHULUOAKNWGVBWKVGWIAKDOZPQRQUAWDWBWDWGKUTAIGZHWBULUTAKNWGVBWMWAWIWMWHWKFWAUMUOAKUFWH
    VCWKVGWJWLRQPQUAUBUCUGUH $.
$}

$( q10_11_27: a lemma of the Lean repository; Lean PM.q10_11_27 at ind. $)
${
  $d ph x $.
  $d ph y $.
  $d ps x $.
  $d ps y $.
  $d x y $.
  q10_11_27.1 $e |- ( ( ph x ) -> ( ps x ) ) $.
  q10_11_27 $p |- ( ( all ph ) -> ( all ps ) ) $=
    ( v.y wap wi tlam wall bt-imp0 cv-bap0 cv-imp cv-trans cv-sym cv-mp q10_11 wfimp q10_27
    df-fimp cv-refl ax-mp )
    EBFZECFZGEHZIZBICIGZAUDABFZACFZGZAUDFZDUJUIUJAUBEHFZAUCEHFZGUIUBUCEAJUKUGULUHEABKEACKLMNOPBCQZUF
    GUEUFGBCRUMUEUFUFEBCSUFTLOUA $.
$}

$( q10_3: PM *10.3, Vol. I (1910) p. 150; Lean PM.q10_3 at ind. $)
${
  $d ch v $.
  $d ch x $.
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_3 $p |- ( ( ( fimp ph ps ) /\ ( fimp ps ch ) ) -> ( fimp ph ch ) ) $=
    ( wfimp wa v.x wap wi tlam wall v.v wb q10_22 bt-imp0 cv-bap0 cv-imp cv-trans cv-and
    cv-all0 df-fimp cv-sym cv-iff cv-mp qiffMpr t3_33 bt-and0 q10_11_27 cv-refl qsyl )
    ABDZBCDZEZFAGZFBGZHZUNFCGZHZEZFIZJZACDZUTULFKAGZKBGZHZKIZGZFVCKCGZHZKIZGZEZFIJZVEJZVIJZEZLUTULLF
    VEVIMVLUTVOULVKURFVFUOVJUQVFFVBKIGZFVCKIGZHUOVBVCKFNVPUMVQUNKFAOKFBOZPQVJVQFVGKIGZHUQVCVGKFNVQUN
    VSUPVRKFCOPQRSVMUJVNUKUJVMKABTUAUKVNKBCTUARUBUCUDUTUMUPHFIZJZHUTVAHKUSVTVDVHEZVBVGHZHKUSGZKVTGZH
    VBVCVGUEWBWDWCWEWDWBWDKUOFIGZKUQFIGZEWBUOUQFKUFWFVDWGVHWFKUMFIGZKUNFIGZHVDUMUNFKNWHVBWIVCFKAOZFK
    BOZPQWGWIKUPFIGZHVHUNUPFKNWIVCWLVGWKFKCOZPQRQUAWEWCWEWHWLHWCUMUPFKNWHVBWLVGWJWMPQUAPUCUGUTUTWAVA
    UTUHVAWAFACTUAPUCUI $.
$}

$( q10_301: PM *10.301, Vol. I (1910) p. 151; Lean PM.q10_301 at ind. $)
${
  $d ch v $.
  $d ch x $.
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_301 $p |- ( ( ( fiff ph ps ) /\ ( fiff ps ch ) ) -> ( fiff ph ch ) ) $=
    ( wfiff wa v.x wap wb tlam wall v.v q10_22 bt-iff0 cv-bap0 cv-iff cv-trans cv-and cv-all0
    df-fiff cv-sym cv-mp qiffMpr wi t4_22 bt-and0 cv-imp q10_11_27 cv-refl qsyl )
    ABDZBCDZEZFAGZFBGZHZUNFCGZHZEZFIZJZACDZUTULFKAGZKBGZHZKIZGZFVCKCGZHZKIZGZEZFIJZVEJZVIJZEZHUTULHF
    VEVILVLUTVOULVKURFVFUOVJUQVFFVBKIGZFVCKIGZHUOVBVCKFMVPUMVQUNKFANKFBNZOPVJVQFVGKIGZHUQVCVGKFMVQUN
    VSUPVRKFCNOPQRVMUJVNUKUJVMKABSTUKVNKBCSTQOUAUBUTUMUPHFIZJZUCUTVAUCKUSVTVDVHEZVBVGHZUCKUSGZKVTGZU
    CVBVCVGUDWBWDWCWEWDWBWDKUOFIGZKUQFIGZEWBUOUQFKUEWFVDWGVHWFKUMFIGZKUNFIGZHVDUMUNFKMWHVBWIVCFKANZF
    KBNZOPWGWIKUPFIGZHVHUNUPFKMWIVCWLVGWKFKCNZOPQPTWEWCWEWHWLHWCUMUPFKMWHVBWLVGWJWMOPTUFUAUGUTUTWAVA
    UTUHVAWAFACSTUFUAUI $.
$}

$( q10_31: PM *10.31, Vol. I (1910) p. 151; Lean PM.q10_31 at ind. $)
${
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u x $.
  $d v x $.
  q10_31 $p |- ( ( fimp ph ps ) -> ( all ( \ x . ( ( ( ph x ) /\ ( ch x ) ) -> ( ( ps x ) /\ ( ch x ) ) ) ) ) ) $=
    ( wap wi tlam wall wa wfimp v.v t3_45 bt-imp0 cv-bap0 cv-imp cv-trans cv-sym bt-and0 cv-and
    cv-mp q10_11_27 v.u cv-cbv0 df-fimp cv-refl )
    ABEZACEZFZAGZHZUFADEZIZUGUKIZFAGZHZFBCJZUOFKUIUNKBEZKCEZFZUQKDEZIZURUTIZFZFKUIEZKUNEZFUQURUTLUSV
    DVCVEVDUSVDKUFAGEZKUGAGEZFUSUFUGAKMVFUQVGURAKBNZAKCNZOPQVEVCVEKULAGEZKUMAGEZFVCULUMAKMVJVAVKVBVJ
    VFKUKAGEZIVAUFUKAKRVFUQVLUTVHAKDNZSPVKVGVLIVBUGUKAKRVGURVLUTVIVMSPOPQOTUAUJUPUOUOUJUBBEZUBCEZFZU
    BGZHZUPVRUJVPUHUBAAVQEAVNUBGEZAVOUBGEZFUHVNVOUBAMVSUFVTUGUBABNUBACNOPUCQUPVRUBBCUDQPUOUEOT $.
$}

$( q10_311: PM *10.311, Vol. I (1910) p. 151; Lean PM.q10_311 at ind. $)
${
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u x $.
  $d v x $.
  q10_311 $p |- ( ( fiff ph ps ) -> ( all ( \ x . ( ( ( ph x ) /\ ( ch x ) ) <-> ( ( ps x ) /\ ( ch x ) ) ) ) ) ) $=
    ( wap wb tlam wall wa wi wfiff v.v t4_36 bt-iff0 cv-bap0 cv-iff cv-trans cv-sym bt-and0
    cv-and cv-imp cv-mp q10_11_27 v.u cv-cbv0 df-fiff cv-refl )
    ABEZACEZFZAGZHZUHADEZIZUIUMIZFAGZHZJBCKZUQJLUKUPLBEZLCEZFZUSLDEZIZUTVBIZFZJLUKEZLUPEZJUSUTVBMVAV
    FVEVGVFVAVFLUHAGEZLUIAGEZFVAUHUIALNVHUSVIUTALBOZALCOZPQRVGVEVGLUNAGEZLUOAGEZFVEUNUOALNVLVCVMVDVL
    VHLUMAGEZIVCUHUMALSVHUSVNVBVJALDOZTQVMVIVNIVDUIUMALSVIUTVNVBVKVOTQPQRUAUBUCULURUQUQULUDBEZUDCEZF
    ZUDGZHZURVTULVRUJUDAAVSEAVPUDGEZAVQUDGEZFUJVPVQUDANWAUHWBUIUDABOUDACOPQUERURVTUDBCUFRQUQUGUAUB $.
$}

$( q10_32: PM *10.32, Vol. I (1910) p. 151; Lean PM.q10_32 at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_32 $p |- ( ( fiff ph ps ) <-> ( fiff ps ph ) ) $=
    ( wfiff v.x wap wi tlam wall wa v.v wb q10_22 wn wo df-and bt-imp0 cv-bap0 cv-imp cv-trans
    cv-neg cv-or cv-sym df-iff cv-all0 df-fiff cv-cbv0 cv-and cv-iff cv-mp wfimp t4_3 df-fimp
    cv-refl qiffSymm qiffTrans )
    ABCZDAEZDBEZFZDGZHZURUQFZDGZHZIZBACZDJAEZJBEZFZJGZEZDVHVGFZJGZEZIZDGHZVJHZVMHZIZKUPVEKDVJVMLVPUP
    VSVEVPUQURKZDGHZUPVOVTDVOVKMZVNMZNZMZVTVKVNOWEUSVBIZVTWEUSMZVBMZNZMZWFWDWIWBWGWCWHVKUSVKDVGJGEZD
    VHJGEZFUSVGVHJDPWKUQWLURJDAQZJDBQZRSTZVNVBVNWLWKFVBVHVGJDPWLURWKUQWNWMRSTZUATWFWJUSVBOUBSVTWFUQU
    RUCUBSSUDUPWADABUEUBSVQVAVRVDVAVQUSVIDJJUTEJUQDGEZJURDGEZFVIUQURDJPWQVGWRVHDJAQZDJBQZRSUFUBVDVRV
    BVLDJJVCEWRWQFVLURUQDJPWRVHWQVGWTWSRSUFUBUGUHUIVEBAUJZABUJZIZVFXBXAIZXCKVEXCKXBXAUKXDVEXCXCXBVAX
    AVDDABULDBAULUGXCUMUHUIVFXCVNVKIZDGHZVRVQIZKVFXCKDVMVJLXFVFXGXCXFURUQKZDGHZVFXEXHDXEWCWBNZMZXHVN
    VKOXKVBUSIZXHXKWHWGNZMZXLXJXMWCWHWBWGWPWOUATXLXNVBUSOUBSXHXLURUQUCUBSSUDVFXIDBAUEUBSVRXAVQXBXAVR
    JBAULUBXBVQJABULUBUGUHUIUNUOUO $.
$}

$( q10_321: PM *10.321, Vol. I (1910) p. 151; Lean PM.q10_321 at ind. $)
${
  q10_321 $p |- ( ( ( fiff ph ps ) /\ ( fiff ph ch ) ) -> ( fiff ps ch ) ) $=
    ( wfiff wa wi q10_32 qiffMp t3_45 ax-mp q10_301 qsyl )
    ABDZACDZEZBADZNEZBCDMPFOQFMPABGHMPNIJBACKL $.
$}

$( q10_322: PM *10.322, Vol. I (1910) p. 151; Lean PM.q10_322 at ind. $)
${
  q10_322 $p |- ( ( ( fiff ps ph ) /\ ( fiff ch ph ) ) -> ( fiff ps ch ) ) $=
    ( wfiff wa wi t2_08 q10_32 qiffMp qandI t3_47 ax-mp q10_301 qsyl )
    BADZCADZEZOACDZEZBCDOOFZPRFZEQSFTUAOGPRCAHIJOPORKLBACMN $.
$}

$( qcomp: a lemma of the Lean repository; Lean PM.qcomp at formulas only. $)
${
  qcomp.1 $e |- ( a -> b ) $.
  qcomp.2 $e |- ( a -> c ) $.
  qcomp $p |- ( a -> ( b /\ c ) ) $=
    ( wi wa qandI t3_43 ax-mp )
    ABFZACFZGABCGFKLDEHABCIJ $.
$}

$( q10_33: PM *10.33, Vol. I (1910) p. 152; Lean PM.q10_33 at ind. $)
${
  $d p u $.
  $d p v $.
  $d p x $.
  $d p z $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph z $.
  $d u x $.
  $d v x $.
  $d x z $.
  q10_33 $p |- ( ( all ( \ x . ( ( ph x ) /\ p ) ) ) <-> ( ( all ph ) /\ p ) ) $=
    ( wap wa tlam wall v.v v.z wi q10_1 cv-refl bt-and0 cv-bap0 cv-bvac0 cv-and cv-trans cv-imp
    cv-mp t3_26 qsyl cv-cbv0 cv-sym q10_11_21 v.y t3_27 qcomp v.u t3_45 ax-mp qiffI )
    BCDZAEZBFZGZCGZAEZUOUPAUOHCICDZAEZIFZGZHCDZJUOVBJVAVBAEZVBVAHUTDZJVAVCJHUTKVAVAVDVCVALVDHURIFDZH
    AIFDZEVCURAIHMVEVBVFAIHCNAIHOPQRSVBATUAVAUOVBVBUOVAUMUSBIIUNDIULBFZDZIABFZDZEUSULABIMVHURVJABICN
    ABIOPQUBUCVBLRSUDUOUECDZAEZAUOUEUNDZJUOVLJUEUNKUOUOVMVLUOLVMUEVGDZUEVIDZEVLULABUEMVNVKVOABUECNAB
    UEOPQRSVKAUFUAUGUQUHUNUQUHCDZAEZJZUQUHUNDZJUPVPJVRUHCKUPVPAUIUJUQUQVQVSUQLVSVQVSUHVGDZUHVIDZEVQU
    LABUHMVTVPWAABUHCNABUHOPQUCRSUDUK $.
$}

$( qiffNeg: a lemma of the Lean repository; Lean PM.qiffNeg at formulas only. $)
${
  qiffNeg.1 $e |- ( a <-> b ) $.
  qiffNeg $p |- ( -. a <-> -. b ) $=
    ( wb wn t4_11 qiffMp ax-mp )
    ABDZAEBEDZCIJABFGH $.
$}

$( q10_34: PM *10.34, Vol. I (1910) p. 152; Lean PM.q10_34 at ind. $)
${
  $d p u $.
  $d p v $.
  $d p x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d u x $.
  $d v x $.
  q10_34 $p |- ( ( ex ( \ x . ( ( ph x ) -> p ) ) ) <-> ( ( all ph ) -> p ) ) $=
    ( wap wi tlam wex wn wa wall wb v.v t4_61 cv-bneg0 bt-imp0 cv-bap0 cv-bvac0 cv-imp cv-trans
    cv-neg cv-sym bt-and0 cv-and cv-iff cv-mp q10_11_271 qiffNeg v.u cv-cbv0 cv-all0 df-ex
    cv-refl q10_33 wo t4_53 t4_6 qiffSymm qiffTrans )
    BCDZAEZBFZGZUSAHZIBFZJZHZCJZAEZUTHZBFZJZHZVFKVBVFKVKVELVJVDLCDZAEZHZVMVCIZKLVJDZLVDDZKVMAMVOVQVP
    VRVQVOVQLVADZHVOUTBLNVSVNVSLUSBFZDZLABFZDZEVNUSABLOWAVMWCABLCPZABLQRSTSUAVRVPVRWALVCBFDZIVPUSVCB
    LUBWAVMWEVCWDVCBLQUCSUAUDUEUFUGVLVBVFVFVLUHVADZHZUHFJZHZVBVKWHVKUHCDZAEZHZUHFJWHVIWLBUHUHVJDWGWL
    UTBUHNWFWKWFUHVTDZUHWBDZEWKUSABUHOWMWJWNABUHCPABUHQRSZTSUIWLWGUHWKWFWFWKWOUATUJSTVBWIUHVAUKUASVF
    ULUDUEVFVGVCIZHZVHVEWPVCBCUMUGWQVGHAUNZVHVGAUOVHWRVGAUPUQURURUR $.
$}

$( q10_35: PM *10.35, Vol. I (1910) p. 152; Lean PM.q10_35 at ind. $)
${
  $d i p $.
  $d i ph $.
  $d i v $.
  $d i x $.
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d t x $.
  $d u x $.
  $d v x $.
  q10_35 $p |- ( ( ex ( \ x . ( p /\ ( ph x ) ) ) ) <-> ( p /\ ( ex ph ) ) ) $=
    ( wap wa tlam wex wi wall v.v t3_26 bt-imp0 bt-and0 cv-bvac0 cv-bap0 cv-and cv-trans cv-imp
    cv-sym cv-mp q10_11 wb q10_23 cv-refl cv-all0 v.i wn df-ex cv-neg cv-iff qiffMp ax-mp v.u
    t3_27 wfimp q10_28 df-fimp cv-cbv0 qcomp v.t t3_2 q10_11_21 qsyl t3_31 qiffI )
    ABCDZEZBFZGZACGZEZVIAVJVGAHZBFZIZVIAHZJVMAJCDZEZAHZJVMDZAVPKVSVRVSJVHDZJABFZDZHVRVGABJLVTVQWBAVT
    WBJVFBFZDZEVQAVFBJMWBAWDVPABJNZBJCOPQWERQSTUAVNVOBVQJFZDZAHZBFIZWFGZAHZUBVNVOUBABWFUCWIVNWKVOWHV
    LBWGVGAAWGBAJFZDZBVPJFZDZEVGAVPJBMWMAWOVFAJBNJBCOPQAUDZRUEWJVIAAWJUFWFDZUGZUFFIZUGZVIUFWFUHWTUFV
    HDZUGZUFFIZUGZVIWSXCWRXBUFWQXAWQAUFCDZEZXAWQUFWLDZUFWNDZEXFAVPJUFMXGAXHXEAJUFNJUFCOPQXAXFXAUFWAD
    ZUFWCDZEXFAVFBUFMXIAXJXEABUFNBUFCOZPQZSQUIUEUIVIXDUFVHUHSQQWPRUJTUKULVGVFHZBFZIZVIVJHZUMXNAUMCDZ
    EZXQHZUMXNDZAXQUNXTXSXTUMVHDZUMWCDZHXSVGVFBUMLYAXRYBXQYAUMWADZYBEXRAVFBUMMYCAYBXQABUMNBUMCOZPQYD
    RQSTUAVHCUOZXPHXOXPHVHCUPYEXOXPXPYEXAXEHZUFFIZXOUFVHCUQYGXFXEHZUFFIZXOYFYHUFXAXFXEXEXLXEUDZRUEXO
    YIXMYHBUFUFXNDXAXJHYHVGVFBUFLXAXFXJXEXLXKRQURSQQXPUDRTULUSAVJVIHZHVKVIHAVFVGHZBFZIZYKAUTYMAUTCDZ
    AYOEZHZHAUTYMDZHAYOVAAAYQYRWPYRYQYRUTWCDZUTVHDZHYQVFVGBUTLYSYOYTYPBUTCOZYTUTWADZYSEYPAVFBUTMUUBA
    YSYOABUTNUUAPQRQSRTVBCVHUOZYKHYNYKHCVHUPUUCYNYKYKUUCXEXAHZUFFIZYNUFCVHUQUUEXEXFHZUFFIZYNUUDUUFUF
    XEXEXAXFYJXLRUEYNUUGYLUUFBUFUFYMDXJXAHUUFVFVGBUFLXJXEXAXFXKXLRQURSQQYKUDRTVCAVJVIVDULVE $.
$}

$( q10_36: PM *10.36, Vol. I (1910) p. 153; Lean PM.q10_36 at ind. $)
${
  $d p u $.
  $d p v $.
  $d p x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d u v $.
  $d u x $.
  $d v x $.
  q10_36 $p |- ( ( ex ( \ x . ( ( ph x ) \/ p ) ) ) <-> ( ( ex ph ) \/ p ) ) $=
    ( wap wo tlam wex wn wi wb wall v.v t4_64 qiffSymm bt-iff0 cv-bor0 cv-bap0 cv-bvac0 cv-or
    cv-trans bt-imp0 cv-bneg0 cv-neg cv-imp cv-iff cv-sym cv-mp q10_11 wfiff q10_281 v.u
    df-fiff cv-all0 cv-cbv0 cv-refl ax-mp q10_34 df-ex cv-red0 t4_6 qiffTrans )
    BCDZAEZBFZGZVBHZAIZBFZGZCGZAEZVCVGJZBFZKZVEVIJZLVMLCDZAEZVPHZAIZJZLVMDZVSVQVPAMNWAVTWALVDDZLVHDZ
    JVTVCVGBLOWBVQWCVSWBLVBBFZDZLABFZDZEVQVBABLPWEVPWGABLCQZABLRZSTWCLVFBFZDZWGIVSVFABLUAWKVRWGAWKWE
    HVRVBBLUBWEVPWHUCTZWIUDTUETUFUGUHVDVHUIZVOIVNVOIVDVHUJWMVNVOVOWMUKVDDZUKVHDZJZUKFKZVNUKVDVHULWQU
    KCDZAEZWRHZAIZJZUKFKZVNWPXBUKWNWSWOXAWNUKWDDZUKWFDZEWSVBABUKPXDWRXEABUKCQZABUKRZSTWOUKWJDZXEIXAV
    FABUKUAXHWTXEAXHXDHWTVBBUKUBXDWRXFUCTXGUDTUEZUMVNXCVLXBBUKUKVMDWPXBVCVGBUKOXITUNUFTTVOUOUDUGUPVI
    WJKZAIZVKBVRLFZDZAIZBFZGZXLKZAIZJVIXKJABXLUQXPVIXRXKXPUKXODZHZUKFKZHZVIUKXOURYBWOHZUKFKZHZVIYAYD
    XTYCUKXSWOXNVGBUKXMVFAAXMBVPLFDZHVFVPLBUBYFVBLBCQUCTAUOZUDUSUCUMUCVIYEUKVHURUFTTXQXJAAXJXQVFVRBL
    WLUNUFYGUDUEUGXKXJHZAEZJXKVKJXJAUTXKXKYIVKXKUOYHVJAAYHWTUKFZKZHZVJXJYKYKXJWTVFUKBBYJDBWRUKFDZHVF
    WRUKBUBYMVBUKBCQUCTUNUFUCVJYLUKCURUFTYGSUEUGVAVA $.
$}

$( q10_37: PM *10.37, Vol. I (1910) p. 153; Lean PM.q10_37 at ind. $)
${
  $d p u $.
  $d p v $.
  $d p x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d u x $.
  $d v x $.
  q10_37 $p |- ( ( ex ( \ x . ( p -> ( ph x ) ) ) ) <-> ( p -> ( ex ph ) ) ) $=
    ( wap wi tlam wex wn wo wb wall v.v t4_31 bt-iff0 cv-bor0 cv-bvac0 cv-bap0 cv-or cv-trans
    cv-iff cv-sym cv-mp q10_11 wfiff q10_281 v.u df-fiff cv-all0 cv-cbv0 df-ex df-imp cv-red0
    cv-neg cv-refl cv-imp ax-mp q10_36 qiffTrans )
    ABCDZEZBFZGZUSAHZIZBFZGZACGZEZVCUSIZVDJZBFZKZVBVFJZLVKVCLCDZIZVNVCIZJZLVKDZVCVNMVRVQVRLVIBFZDZLV
    EDZJVQVIVDBLNVTVOWAVPVTLVCBFZDZLUSBFZDZIVOVCUSBLOWCVCWEVNVCBLPZBLCQZRSWAWEWCIVPUSVCBLOWEVNWCVCWG
    WFRSTSUAUBUCVSVEUDZVSGZVFJZEVLVMEVSVEUEWHVLWJVMWHUFVSDZUFVEDZJZUFFKZVLUFVSVEUGWNVCUFCDZIZWOVCIZJ
    ZUFFKZVLWMWRUFWKWPWLWQWKUFWBDZUFWDDZIWPVCUSBUFOWTVCXAWOVCBUFPZBUFCQZRSWLXAWTIWQUSVCBUFOXAWOWTVCX
    CXBRSTZUHVLWSVJWRBUFUFVKDWMWRVIVDBUFNXDSUIUASSWIVBVFVFWIWKHZUFFKZHZVBUFVSUJXGUFVADZHZUFFKZHZVBXF
    XJXEXIUFWKXHVIUTBUFUTVIAUSUKUAULUMUHUMVBXKUFVAUJUASSVFUNTUOUBUPVFVGVCIZVHVCBCUQXLVCVGIZJXLVHJVGV
    CMXLXLXMVHXLUNVHXMAVGUKUATUBURUR $.
$}

$( q10_39: PM *10.39, Vol. I (1910) p. 153; Lean PM.q10_39 at ind. $)
${
  $d ch u $.
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d th u $.
  $d th v $.
  $d th x $.
  $d u x $.
  $d v x $.
  q10_39 $p |- ( ( ( fimp ph ch ) /\ ( fimp ps th ) ) -> ( fimp ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ( \ x . ( ( ch x ) /\ ( th x ) ) ) ) ) $=
    ( wfimp wa wap wi tlam wall v.v wb q10_22 bt-imp0 cv-bap0 cv-imp cv-trans cv-and cv-all0
    df-fimp cv-sym cv-iff cv-mp qiffMpr t3_47 bt-and0 q10_11_27 cv-refl v.u cv-cbv0 qsyl )
    BDFZCEFZGZABHZADHZIZACHZAEHZIZGZAJZKZUPUSGZAJZUQUTGZAJZFZVDUOALBHZLDHZIZLJZHZALCHZLEHZIZLJZHZGZA
    JKZVMKZVRKZGZMVDUOMAVMVRNWAVDWDUOVTVBAVNURVSVAVNAVJLJHZAVKLJHZIURVJVKLAOWEUPWFUQLABPLADPQRVSAVOL
    JHZAVPLJHZIVAVOVPLAOWGUSWHUTLACPLAEPQRSTWBUMWCUNUMWBLBDUAUBUNWCLCEUAUBSUCUDUEVDVEVGIZAJZKZIVDVII
    LVCWJVLVQGZVJVOGZVKVPGZIZILVCHZLWJHZIVJVOVKVPUFWLWPWOWQWPWLWPLURAJHZLVAAJHZGWLURVAALUGWRVLWSVQWR
    LUPAJZHZLUQAJZHZIVLUPUQALOXAVJXCVKALBPZALDPZQRWSLUSAJZHZLUTAJZHZIVQUSUTALOXGVOXIVPALCPZALEPZQRSR
    UBWQWOWQLVFHZLVHHZIWOVEVGALOXLWMXMWNXLXAXGGWMUPUSALUGXAVJXGVOXDXJSRXMXCXIGWNUQUTALUGXCVKXIVPXEXK
    SRQRUBQUDUHVDVDWKVIVDUIWKUJVFHZUJVHHZIZUJJKZVIWKUJBHZUJCHZGZUJDHZUJEHZGZIZUJJKXQWIYDAUJUJWJHXPYD
    VEVGAUJOXNXTXOYCXNUJWTHZUJXFHZGXTUPUSAUJUGYEXRYFXSAUJBPAUJCPSRZXOUJXBHZUJXHHZGYCUQUTAUJUGYHYAYIY
    BAUJDPAUJEPSRZQRUKYDXPUJXTXNYCXOXNXTYGUBXOYCYJUBQTRVIXQUJVFVHUAUBRQUDUL $.
$}

$( qfiffMp: a lemma of the Lean repository; Lean PM.qfiffMp at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  qfiffMp $p |- ( ( fiff ph ps ) -> ( fimp ph ps ) ) $=
    ( wfiff v.x wap wi tlam wall wa wfimp v.v wb q10_22 wn wo df-and bt-imp0 cv-bap0 cv-imp
    cv-trans cv-neg cv-or cv-sym df-iff cv-all0 df-fiff cv-cbv0 cv-and cv-iff cv-mp qiffMp
    t3_26 cv-refl df-fimp qsyl )
    ABCZDAEZDBEZFZDGZHZURUQFZDGZHZIZABJZUPVEDKAEZKBEZFZKGZEZDVHVGFZKGZEZIZDGHZVJHZVMHZIZLUPVELDVJVMM
    VPUPVSVEVPUQURLZDGHZUPVOVTDVOVKNZVNNZOZNZVTVKVNPWEUSVBIZVTWEUSNZVBNZOZNZWFWDWIWBWGWCWHVKUSVKDVGK
    GEZDVHKGEZFUSVGVHKDQWKUQWLURKDARZKDBRZSTUAVNVBVNWLWKFVBVHVGKDQWLURWKUQWNWMSTUAUBUAWFWJUSVBPUCTVT
    WFUQURUDUCTTUEUPWADABUFUCTVQVAVRVDVAVQUSVIDKKUTEKUQDGEZKURDGEZFVIUQURDKQWOVGWPVHDKARZDKBRZSTUGUC
    VDVRVBVLDKKVCEWPWOFVLURUQDKQWPVHWOVGWRWQSTUGUCUHUIUJUKVEVAFVEVFFVAVDULVEVEVAVFVEUMVFVADABUNUCSUJ
    UO $.
$}

$( qfiffMpr: a lemma of the Lean repository; Lean PM.qfiffMpr at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  qfiffMpr $p |- ( ( fiff ph ps ) -> ( fimp ps ph ) ) $=
    ( wfiff v.x wap wi tlam wall wa wfimp v.v wb q10_22 wn wo df-and bt-imp0 cv-bap0 cv-imp
    cv-trans cv-neg cv-or cv-sym df-iff cv-all0 df-fiff cv-cbv0 cv-and cv-iff cv-mp qiffMp
    t3_27 cv-refl df-fimp qsyl )
    ABCZDAEZDBEZFZDGZHZURUQFZDGZHZIZBAJZUPVEDKAEZKBEZFZKGZEZDVHVGFZKGZEZIZDGHZVJHZVMHZIZLUPVELDVJVMM
    VPUPVSVEVPUQURLZDGHZUPVOVTDVOVKNZVNNZOZNZVTVKVNPWEUSVBIZVTWEUSNZVBNZOZNZWFWDWIWBWGWCWHVKUSVKDVGK
    GEZDVHKGEZFUSVGVHKDQWKUQWLURKDARZKDBRZSTUAVNVBVNWLWKFVBVHVGKDQWLURWKUQWNWMSTUAUBUAWFWJUSVBPUCTVT
    WFUQURUDUCTTUEUPWADABUFUCTVQVAVRVDVAVQUSVIDKKUTEKUQDGEZKURDGEZFVIUQURDKQWOVGWPVHDKARZDKBRZSTUGUC
    VDVRVBVLDKKVCEWPWOFVLURUQDKQWPVHWOVGWRWQSTUGUCUHUIUJUKVEVDFVEVFFVAVDULVEVEVDVFVEUMVFVDDBAUNUCSUJ
    UO $.
$}

$( q10_4: PM *10.4, Vol. I (1910) p. 153; Lean PM.q10_4 at ind. $)
${
  $d ch u $.
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d th u $.
  $d th v $.
  $d th x $.
  $d u v $.
  $d u x $.
  $d v x $.
  q10_4 $p |- ( ( ( fiff ph ch ) /\ ( fiff ps th ) ) -> ( fiff ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ( \ x . ( ( ch x ) /\ ( th x ) ) ) ) ) $=
    ( wfiff wa wap tlam wfimp wi qfiffMp qandI t3_47 ax-mp q10_39 qsyl qfiffMpr qcomp v.v wall
    wb q10_22 v.u bt-and0 bt-imp0 cv-bap0 cv-and cv-trans cv-imp cv-red0 cv-cbv0 wn wo df-and
    cv-sym df-iff cv-all0 bt-iff0 cv-iff df-fiff df-fimp cv-mp qiffMpr )
    BDFZCEFZGZABHZACHZGZAIZADHZAEHZGZAIZJZVOVKJZGZVKVOFZVGVPVQVGBDJZCEJZGZVPVEVTKZVFWAKZGVGWBKWCWDBD
    LCELMVEVFVTWANOABCDEPQVGDBJZECJZGZVQVEWEKZVFWFKZGVGWGKWHWIBDRCERMVEVFWEWFNOADEBCPQSVSVRATBHZTCHZ
    GZTDHZTEHZGZKZTIZHZAWOWLKZTIZHZGZAIZUAZWQUAZWTUAZGZUBVSVRUBAWQWTUCXDVSXGVRXDTVKHZTVOHZUBZTIZUAZV
    SXDUDBHZUDCHZGZUDDHZUDEHZGZUBZUDIUAZXLXDXOXRKZXRXOKZGZUDIUAXTXBYCAUDUDXCHUDWRAIHZUDXAAIHZGYCWRXA
    AUDUEYDYAYEYBYDUDVJVNKZAIHZYAWRYFAUDWRAWLTIZHZAWOTIZHZKYFWLWOTAUFYIVJYKVNYIAWJTIZHZAWKTIZHZGVJWJ
    WKTAUEYMVHYOVITABUGTACUGUHUIZYKAWMTIZHZAWNTIZHZGVNWMWNTAUEYRVLYTVMTADUGTAEUGUHUIZUJUIUKYGUDVKHZU
    DVOHZKYAVJVNAUDUFUUBXOUUCXRUUBUDVHAIZHZUDVIAIZHZGXOVHVIAUDUEUUEXMUUGXNAUDBUGAUDCUGUHUIZUUCUDVLAI
    ZHZUDVMAIZHZGXRVLVMAUDUEUUJXPUULXQAUDDUGAUDEUGUHUIZUJUIUIYEUDVNVJKZAIHZYBXAUUNAUDXAYKYIKUUNWOWLT
    AUFYKVNYIVJUUAYPUJUIUKUUOUUCUUBKYBVNVJAUDUFUUCXRUUBXOUUMUUHUJUIUIUHUIULYCXSUDYCYAUMYBUMUNUMZXSYA
    YBUOZUUPYCXSYCUUPUUQUPXSYCXOXRUQUPUIUIURUIXLXTXJXSTUDUDXKHUDXHTIHZUDXITIHZUBXSXHXITUDUSUURXOUUSX
    RUURUDYHHZXOXHWLTUDXHTUUDHZTUUFHZGWLVHVIATUEUVAWJUVBWKATBUGATCUGUHUIZUKUUTUDYLHZUDYNHZGXOWJWKTUD
    UEUVDXMUVEXNTUDBUGTUDCUGUHUIUIUUSUDYJHZXRXIWOTUDXITUUIHZTUUKHZGWOVLVMATUEUVGWMUVHWNATDUGATEUGUHU
    IZUKUVFUDYQHZUDYSHZGXRWMWNTUDUEUVJXPUVKXQTUDDUGTUDEUGUHUIUIUTUIULUPUIVSXLTVKVOVAUPUIXEVPXFVQXEXH
    XIKZTIUAZVPWPUVLTWLXHWOXIXHWLUVCUPZXIWOUVIUPZUJURVPUVMTVKVOVBUPUIXFXIXHKZTIUAZVQWSUVPTWOXIWLXHUV
    OUVNUJURVQUVQTVOVKVBUPUIUHUTVCVDQ $.
$}

$( q10_41: PM *10.41, Vol. I (1910) p. 154; Lean PM.q10_41 at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_41 $p |- ( ( ( all ph ) \/ ( all ps ) ) -> ( all ( \ x . ( ( ph x ) \/ ( ps x ) ) ) ) ) $=
    ( wall wo v.v wap tlam wi wa q10_1 t2_2 qsyl ax-add q10_13 t3_44 ax-mp cv-refl cv-bor0
    cv-bap0 cv-or cv-trans cv-sym cv-imp cv-mp q10_11_21 )
    BDZCDZEZFABGZACGZEAHZUIFBGZFCGZEZIZUIFULGZIUGUOIZUHUOIZJUPURUSUGUMUOFBKUMUNLMUHUNUOFCKUMUNNMOUOU
    GUHPQUIUIUOUQUIRUQUOUQFUJAHGZFUKAHGZEUOUJUKAFSUTUMVAUNAFBTAFCTUAUBUCUDUEUF $.
$}

$( q10_411: PM *10.411, Vol. I (1910) p. 154; Lean PM.q10_411 at ind. $)
${
  $d ch u $.
  $d ch v $.
  $d ch x $.
  $d ch y $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d ps y $.
  $d th u $.
  $d th v $.
  $d th x $.
  $d th y $.
  $d u x $.
  $d v x $.
  q10_411 $p |- ( ( ( fiff ph ch ) /\ ( fiff ps th ) ) -> ( fiff ( \ x . ( ( ph x ) \/ ( ps x ) ) ) ( \ x . ( ( ch x ) \/ ( th x ) ) ) ) ) $=
    ( wfiff wa wap wo wb tlam wall wi v.v v.y q10_14 df-fiff cv-sym cv-and bt-iff0 cv-bap0
    cv-iff cv-trans cv-imp cv-mp t4_39 qsyl cv-refl cv-bor0 cv-or q10_11_21 v.u cv-cbv0 cv-all0
    )
    BDFZCEFZGZABHZACHZIZADHZAEHZIZJZAKZLZMUQUTAKZVCAKZFZMUQNVEUQNBHZNCHZIZNDHZNEHZIZJZMUQNVEHZMUQVJV
    MJZVKVNJZGZVPOBHZODHZJOKZLZOCHZOEHZJOKZLZGZNWCHZNWGHZGZMUQVTMNWCWGPWIUQWLVTWDUOWHUPUOWDOBDQRUPWH
    OCEQRSWJVRWKVSWJNWAOKHZNWBOKHZJVRWAWBONTWMVJWNVMONBUAONDUAUBUCWKNWEOKHZNWFOKHZJVSWEWFONTWOVKWPVN
    ONCUAONEUAUBUCSUDUEVJVKVMVNUFUGUQUQVPVQUQUHZVQVPVQNVGHZNVHHZJVPUTVCANTWRVLWSVOWRNURAKZHZNUSAKZHZ
    IVLURUSANUIXAVJXCVKANBUAANCUAUJUCWSNVAAKZHZNVBAKZHZIVOVAVBANUIXEVMXGVNANDUAANEUAUJUCUBUCRUDUEUKU
    QUQVFVIWQVFULVGHZULVHHZJZULKLZVIVFULBHZULCHZIZULDHZULEHZIZJZULKLXKVDXRAULULVEHXJXRUTVCAULTXHXNXI
    XQXHULWTHZULXBHZIXNURUSAULUIXSXLXTXMAULBUAAULCUAUJUCZXIULXDHZULXFHZIXQVAVBAULUIYBXOYCXPAULDUAAUL
    EUAUJUCZUBUCUMXRXJULXNXHXQXIXHXNYARXIXQYDRUBUNUCVIXKULVGVHQRUCUDUE $.
$}

$( q10_412: PM *10.412, Vol. I (1910) p. 154; Lean PM.q10_412 at ind. $)
${
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u x $.
  $d v x $.
  q10_412 $p |- ( ( fiff ph ps ) <-> ( fiff ( \ x . -. ( ph x ) ) ( \ x . -. ( ps x ) ) ) ) $=
    ( wap wb tlam wall wn wfiff v.v t4_11 bt-iff0 cv-bap0 cv-iff cv-trans cv-sym cv-bneg0
    cv-neg cv-mp q10_11_271 v.u cv-cbv0 df-fiff cv-all0 )
    ABDZACDZEZAFZGZUEHZUFHZEZAFZGZEBCIZUJAFZUKAFZIZEJUHUMJBDZJCDZEZUSHZUTHZEZEJUHDZJUMDZEUSUTKVAVEVD
    VFVEVAVEJUEAFZDZJUFAFZDZEVAUEUFAJLVHUSVJUTAJBMZAJCMZNOPVFVDVFJUPDZJUQDZEVDUJUKAJLVMVBVNVCVMVHHVB
    UEAJQVHUSVKROVNVJHVCUFAJQVJUTVLRONOPNSTUIUOUNURUIUABDZUACDZEZUAFZGZUOVSUIVQUGUAAAVRDAVOUAFDZAVPU
    AFDZEUGVOVPUAALVTUEWAUFUAABMUAACMNOUBPUOVSUABCUCPOUNUAUPDZUAUQDZEZUAFGZURUNVOHZVPHZEZUAFGWEULWHA
    UAUAUMDWDWHUJUKAUALWBWFWCWGWBUAVGDZHWFUEAUAQWIVOAUABMROZWCUAVIDZHWGUFAUAQWKVPAUACMROZNOUBWHWDUAW
    FWBWGWCWBWFWJPWCWGWLPNUDOURWEUAUPUQUCPONS $.
$}

$( q10_413: PM *10.413, Vol. I (1910) p. 154; Lean PM.q10_413 at ind. $)
${
  $d ch u $.
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps x $.
  $d th u $.
  $d th x $.
  $d u v $.
  $d u x $.
  $d v x $.
  q10_413 $p |- ( ( ( fiff ph ch ) /\ ( fiff ps th ) ) -> ( fiff ( \ x . ( ( ph x ) -> ( ps x ) ) ) ( \ x . ( ( ch x ) -> ( th x ) ) ) ) ) $=
    ( wfiff wa wap wn tlam wi q10_412 qiffMp t3_45 ax-mp v.v wo q10_411 v.u wb wall df-fiff
    cv-bneg0 cv-bap0 cv-neg cv-trans cv-sym cv-iff cv-all0 cv-refl cv-and cv-or df-imp cv-red0
    cv-imp cv-mp qsyl )
    BDFZCEFZGZABHZIZAJZADHZIZAJZFZUSGZVAACHZKZAJZVDAEHZKZAJZFZURVGKUTVHKURVGABDLMURVGUSNOPBHZIPJZPDH
    ZIPJZFZUSGZAVQHZVIQZAJZAVSHZVLQZAJZFZKVHVOKAVQCVSERWAVHWHVOVTVGUSUSVTSVQHZSVSHZTZSJUAZVGSVQVSUBW
    LSVCHZSVFHZTZSJUAZVGWKWOSWIWMWJWNWISBHZIZWMWISVPPJZHZIWRVPPSUCWTWQPSBUDUEUFWMWRWMSVAAJHZIWRVAASU
    CXAWQASBUDUEUFUGUFWJSDHZIZWNWJSVRPJZHZIXCVRPSUCXEXBPSDUDUEUFWNXCWNSVDAJHZIXCVDASUCXFXBASDUDUEUFU
    GUFUHUIVGWPSVCVFUBUGUFUFUSUJUKWHSWDHZSWGHZTZSJUAZVOSWDWGUBXJSVKHZSVNHZTZSJUAZVOXIXMSXGXKXHXLWCVJ
    ASWCVBVIQZVJWBVBVIVIWBAWSHZIVBVPPAUCXPVAPABUDUEUFVIUJULVJXOVAVIUMUGUFUNWFVMASWFVEVLQZVMWEVEVLVLW
    EAXDHZIVEVRPAUCXRVDPADUDUEUFVLUJULVMXQVDVLUMUGUFUNUHUIVOXNSVKVNUBUGUFUFUOUPUQ $.
$}

$( q10_414: PM *10.414, Vol. I (1910) p. 154; Lean PM.q10_414 at ind. $)
${
  $d ch u $.
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d th u $.
  $d th v $.
  $d th x $.
  $d u v $.
  $d u x $.
  $d v x $.
  q10_414 $p |- ( ( ( fiff ph ch ) /\ ( fiff ps th ) ) -> ( fiff ( \ x . ( ( ph x ) <-> ( ps x ) ) ) ( \ x . ( ( ch x ) <-> ( th x ) ) ) ) ) $=
    ( wfiff wa wap wi tlam wb q10_413 t3_22 qsyl qcomp v.v q10_4 v.u wall df-fiff bt-imp0
    cv-bap0 cv-imp cv-trans cv-sym cv-iff cv-all0 cv-and wn wo df-and cv-neg cv-or df-iff
    cv-red0 cv-mp )
    BDFZCEFZGZABHZACHZIZAJZADHZAEHZIZAJZFZVAUTIZAJZVEVDIZAJZFZGZUTVAKZAJZVDVEKZAJZFZUSVHVMABCDELUSUR
    UQGVMUQURMACBEDLNOPBHZPCHZIPJZPDHZPEHZIPJZFZWAVTIPJZWDWCIPJZFZGZAWBHZAWGHZGZAJZAWEHZAWHHZGZAJZFZ
    IVNVSIAWBWGWEWHQWJVNWSVSWFVHWIVMWFRWBHZRWEHZKZRJSZVHRWBWETXCRVCHZRVGHZKZRJSZVHXBXFRWTXDXAXEWTRBH
    ZRCHZIZXDWTRVTPJZHZRWAPJZHZIXJVTWAPRUAXLXHXNXIPRBUBZPRCUBZUCUDXDXJXDRUTAJHZRVAAJHZIXJUTVAARUAXQX
    HXRXIARBUBZARCUBZUCUDUEUDXARDHZREHZIZXEXARWCPJZHZRWDPJZHZIYCWCWDPRUAYEYAYGYBPRDUBZPREUBZUCUDXEYC
    XERVDAJHZRVEAJHZIYCVDVEARUAYJYAYKYBARDUBZAREUBZUCUDUEUDUFUGVHXGRVCVGTUEUDUDWIRWGHZRWHHZKZRJSZVMR
    WGWHTYQRVJHZRVLHZKZRJSZVMYPYTRYNYRYOYSYNXIXHIZYRYNXNXLIUUBWAVTPRUAXNXIXLXHXPXOUCUDYRUUBYRXRXQIUU
    BVAUTARUAXRXIXQXHXTXSUCUDUEUDYOYBYAIZYSYOYGYEIUUCWDWCPRUAYGYBYEYAYIYHUCUDYSUUCYSYKYJIUUCVEVDARUA
    YKYBYJYAYMYLUCUDUEUDUFUGVMUUARVJVLTUEUDUDUHWSRWNHZRWRHZKZRJSZVSRWNWRTUUGRVPHZRVRHZKZRJSZVSUUFUUJ
    RUUDUUHUUEUUIWMVOARWMWKUIZWLUIZUJZUIZVOWKWLUKUUOVBVIGZVOUUOVBUIZVIUIZUJZUIZUUPUUNUUSUULUUQUUMUUR
    WKVBWKAXKHZAXMHZIVBVTWAPAUAUVAUTUVBVAPABUBZPACUBZUCUDULWLVIWLUVBUVAIVIWAVTPAUAUVBVAUVAUTUVDUVCUC
    UDULUMULUUPUUTVBVIUKUEUDVOUUPUTVAUNUEUDUDUOWQVQARWQWOUIZWPUIZUJZUIZVQWOWPUKUVHVFVKGZVQUVHVFUIZVK
    UIZUJZUIZUVIUVGUVLUVEUVJUVFUVKWOVFWOAYDHZAYFHZIVFWCWDPAUAUVNVDUVOVEPADUBZPAEUBZUCUDULWPVKWPUVOUV
    NIVKWDWCPAUAUVOVEUVNVDUVQUVPUCUDULUMULUVIUVMVFVKUKUEUDVQUVIVDVEUNUEUDUDUOUFUGVSUUKRVPVRTUEUDUDUC
    UPN $.
$}

$( q10_42: PM *10.42, Vol. I (1910) p. 154; Lean PM.q10_42 at ind. $)
${
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u x $.
  $d v x $.
  q10_42 $p |- ( ( ( ex ph ) \/ ( ex ps ) ) <-> ( ex ( \ x . ( ( ph x ) \/ ( ps x ) ) ) ) ) $=
    ( wex wo wap wn tlam wall wa wb t4_51 cv-refl v.u cv-bneg0 cv-bap0 cv-neg cv-trans cv-cbv0
    cv-sym df-ex cv-or cv-iff cv-mp qiffSymm v.v q10_22 cv-and cv-all0 qiffNeg t4_56 bt-and0
    cv-bor0 q10_11_271 qiffTrans )
    BDZCDZEZABFZGZAHZIZACFZGZAHZIZJZGZUSVCEZAHZDZVHURVHVBGZVFGZEZKVHURKVBVFLVHVHVNURVHMVLUPVMUQVLNBF
    ZGZNHZIZGZUPVBVRVRVBVPUTNAAVQFAVONHFZGUTVONAOVTUSNABPQRSTQUPVSNBUATRVMNCFZGZNHZIZGZUQVFWDWDVFWBV
    DNAAWCFAWANHFZGVDWANAOWFVCNACPQRSTQUQWENCUATRUBUCUDUEVHUTVDJZAHZIZGZVKVGWIWIVGAUFBFZGZUFHZFZAUFC
    FZGZUFHZFZJZAHIZWMIZWQIZJZKWIVGKAWMWQUGWTWIXCVGWSWGAWNUTWRVDWNAWKUFHFZGUTWKUFAOXDUSUFABPQRWRAWOU
    FHFZGVDWOUFAOXEVCUFACPQRUHUIXAVBXBVFVBXAUTWLAUFUFVAFZUFUSAHZFZGWLUSAUFOXHWKAUFBPZQRZSTVFXBVDWPAU
    FUFVEFZUFVCAHZFZGWPVCAUFOXMWOAUFCPZQRZSTUHUCUDUEUJWJVIGZAHZIZGZKWJVKKWIXRUFWHXQWLWPJZWKWOEZGZKUF
    WHFZUFXQFZKWKWOUKXTYCYBYDYCXTYCXFXKJXTUTVDAUFULXFWLXKWPXJXOUHRTYDYBYDUFVJFZGYBVIAUFOYEYAYEXHXMEY
    AUSVCAUFUMXHWKXMWOXIXNUBRQRTUCUDUNUJWJWJXSVKWJMXSNVJFZGZNHIZGZVKXRYHXRVOWAEZGZNHIYHXPYKANNXQFYGY
    KVIANOYFYJYFNXGFZNXLFZEYJUSVCANUMYLVOYMWAANBPANCPUBRZQRSYKYGNYJYFYFYJYNTQUIRQVKYINVJUATRUCUDUOUO $.
$}

$( q10_43: PM *10.43, Vol. I (1910) p. 155; Lean PM.q10_43 at ind. $)
${
  $d ph z $.
  $d ps z $.
  q10_43 $p |- ( ( ( fiff ph ps ) /\ ( ph x ) ) <-> ( ( fiff ph ps ) /\ ( ps x ) ) ) $=
    ( v.z wap wb tlam wall wi wfiff wa q10_1 cv-refl bt-iff0 cv-bap0 cv-iff cv-trans cv-imp
    cv-mp t5_32 df-fiff qiffMp ax-mp )
    DBEZDCEZFDGZHZABEZACEZFZIZBCJZUHKULUIKFZUGAUFEZIUKAUFLUGUGUNUJUGMUNAUDDGEZAUEDGEZFUJUDUEDANUOUHU
    PUIDABODACOPQRSUKUMULUJIZUMFUKUMFULUHUITUQUKUMUMULUGUJUJDBCUAUJMRUMMPSUBUC $.
$}

$( q10_5: PM *10.5, Vol. I (1910) p. 155; Lean PM.q10_5 at ind. $)
${
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d t x $.
  $d u x $.
  $d v x $.
  q10_5 $p |- ( ( ex ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ) -> ( ( ex ph ) /\ ( ex ps ) ) ) $=
    ( wap wa tlam wex wi wall v.v t3_26 bt-imp0 bt-and0 cv-bap0 cv-and cv-trans cv-imp cv-sym
    cv-mp q10_11 wfimp q10_28 v.t df-fimp cv-refl cv-all0 cv-cbv0 ax-mp v.u t3_27 qcomp )
    ABDZACDZEZAFZGZBGZCGZUNULHZAFZIZUPUQHZJUTJBDZJCDZEZVCHZJUTDZVCVDKVGVFVGJUODZJULAFZDZHVFUNULAJLVH
    VEVJVCVHVJJUMAFZDZEVEULUMAJMVJVCVLVDAJBNZAJCNOPVMQPRSTUOBUAZVBHVAVBHUOBUBVNVAVBVBVNUCUODZUCBDZHZ
    UCFIZVAUCUOBUDVRVPUCCDZEZVPHZUCFIZVAVQWAUCVOVTVPVPVOUCVIDZUCVKDZEVTULUMAUCMWCVPWDVSAUCBNZAUCCNZO
    PZVPUEQUFVAWBUSWAAUCUCUTDVOWCHWAUNULAUCLVOVTWCVPWGWEQPUGRPPVBUEQSUHUNUMHZAFZIZUPURHZUIWIUIBDZUIC
    DZEZWMHZUIWIDZWLWMUJWPWOWPUIUODZUIVKDZHWOUNUMAUILWQWNWRWMWQUIVIDZWREWNULUMAUIMWSWLWRWMAUIBNAUICN
    ZOPWTQPRSTUOCUAZWKHWJWKHUOCUBXAWJWKWKXAVOVSHZUCFIZWJUCUOCUDXCVTVSHZUCFIZWJXBXDUCVOVTVSVSWGVSUEQU
    FWJXEWHXDAUCUCWIDVOWDHXDUNUMAUCLVOVTWDVSWGWFQPUGRPPWKUEQSUHUK $.
$}

$( q10_51: PM *10.51, Vol. I (1910) p. 155; Lean PM.q10_51 at ind. $)
${
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u v $.
  $d u x $.
  $d v x $.
  q10_51 $p |- ( -. ( ex ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ) <-> ( fimp ph ( \ x . -. ( ps x ) ) ) ) $=
    ( wap wa tlam wex wn wall wfimp v.v wb q10_252 v.u df-ex bt-and0 cv-bap0 cv-and cv-trans
    cv-sym cv-neg cv-all0 cv-iff cv-mp wi wo t4_51 t4_62 qiffSymm qiffTrans cv-bneg0 bt-imp0
    cv-imp q10_11_271 cv-refl cv-cbv0 df-fimp )
    ABDZACDZEZAFZGZHZUTHZAFZIZBUSHZAFZJZKBDZKCDZEZKFZGZHZAVMDZHZAFIZLVCVFLAVMMVOVCVRVFVNVBVNNVMDZHZN
    FIZHZVBNVMOWBNVADZHZNFIZHZVBWAWEVTWDNVSWCVSNBDZNCDZEZWCVSNVJKFZDZNVKKFZDZEWIVJVKKNPWKWGWMWHKNBQK
    NCQRSWCWIWCNURAFZDZNUSAFZDZEWIURUSANPWOWGWQWHANBQZANCQZRSTSUAUBUAVBWFNVAOTSSUAVQVDAVPUTVPAWJDZAW
    LDZEUTVJVKKAPWTURXAUSKABQKACQRSUAUBUCUDVFURVGUEZAFZIZLVFVILKVEXCVLHZVJVKHZUEZLKVEDZKXCDZLXEVJHXF
    UFZXGVJVKUGXGXJVJVKUHUIUJXEXHXGXIXHXEXHKVADZHXEUTAKUKXKVLXKKWNDZKWPDZEVLURUSAKPXLVJXMVKAKBQZAKCQ
    ZRSUASTXIXGXIXLKVHDZUEXGURVGAKULXLVJXPXFXNXPXMHXFUSAKUKXMVKXOUASUMSTUCUDUNVFVFXDVIVFUOXDWGNVHDZU
    EZNFIZVIXDWGWHHZUEZNFIXSXBYAANNXCDWOXQUEYAURVGANULWOWGXQXTWRXQWQHXTUSANUKWQWHWSUASZUMSUPYAXRNWGW
    GXTXQWGUOXQXTYBTUMUBSVIXSNBVHUQTSUCUDUJ $.
$}

$( qiffLeft: a lemma of the Lean repository; Lean PM.qiffLeft at formulas only. $)
${
  qiffLeft.1 $e |- ( r <-> p ) $.
  qiffLeft $p |- ( ( p <-> q ) -> ( r <-> q ) ) $=
    ( wb wi wa t4_22 t3_3 ax-mp )
    CAEZABEZCBEZFZDKLGMFKNFCABHKLMIJJ $.
$}

$( q10_52: PM *10.52, Vol. I (1910) p. 155; Lean PM.q10_52 at ind. $)
${
  $d p x $.
  $d ph x $.
  q10_52 $p |- ( ( ex ph ) -> ( ( all ( \ x . ( ( ph x ) -> p ) ) ) <-> p ) ) $=
    ( wex wi wb wap tlam wall t5_5 q10_23 qiffLeft qsyl )
    CDZNAEZAFBCGAEBHIZAFNAJOAPABCKLM $.
$}

$( q10_53: PM *10.53, Vol. I (1910) p. 155; Lean PM.q10_53 at ind. $)
${
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_53 $p |- ( -. ( ex ph ) -> ( fimp ph ps ) ) $=
    ( wex wn v.x wap tlam wall wfimp q10_252 qiffMp wi v.v t2_21 cv-bneg0 cv-bap0 cv-neg
    cv-trans cv-sym bt-imp0 cv-imp cv-mp q10_11_27 cv-refl df-fimp qsyl )
    ACDZEAFZDEGZHZABIZUGUJEAJKUJUHEBFZLEGZHZLUJUKLMUIUMMAFZDZUOMBFZLZLMUIFZMUMFZLUOUQNUPUSURUTUSUPUS
    MUHEGFZDUPUHEMOVAUOEMAPZQRSUTURUTVAMULEGFZLURUHULEMTVAUOVCUQVBEMBPUARSUAUBUCUJUJUNUKUJUDUKUNEABU
    ESUAUBUF $.
$}

$( q10_541: PM *10.541, Vol. I (1910) p. 155; Lean PM.q10_541 at ind. $)
${
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d ps y $.
  $d u v $.
  $d v x $.
  $d x y $.
  q10_541 $p |- ( ( fimp ph ( \ y . ( p \/ ( ps y ) ) ) ) <-> ( p \/ ( fimp ph ps ) ) ) $=
    ( v.v wap wo tlam wfimp wb wn wall v.x wi v.u ax-assoc df-imp cv-sym cv-refl cv-imp cv-mp
    qiffI bt-imp0 cv-bap0 cv-bor0 cv-bvac0 cv-or cv-trans cv-bneg0 cv-neg cv-iff q10_11_271
    cv-all0 df-fimp cv-cbv0 q10_2 qiffTrans )
    CAEDFZGZEHZIZACDIZGZJCABDFZGBHZIZVCJVAAECFZKZURGZGZEHZLZVCMCFZAMDFZGZNZMHZLZAOCFZKZODFZGZGZOHZLZ
    JVAVLJEVQWDVGUSNZVJJEVQFZEWDFZJWFVJVHUSGZVJNWFVJNVHAURPWIWFVJVJWFWIVGUSQRZVJSZTUAVJWINVJWFNAVHUR
    PVJVJWIWFWKWJTUAUBWFWGVJWHWGWFWGEVMMHFZEVOMHFZNWFVMVOMEUCWLVGWMUSMECUDWMEAMHFZEVNMHFZGUSAVNMEUEW
    NAWOURAMEUFMEDUDUGUHTUHRWHVJWHEAOHFZEWBOHFZGVJAWBOEUEWPAWQVIAOEUFWQEVTOHFZEWAOHFZGVIVTWAOEUEWRVH
    WSURWREVSOHFZKVHVSOEUIWTVGOECUDUJUHOEDUDUGUHUGUHRUKUAULVRVAWEVLVRVMMUTFZNZMHLZVAVPXBMVMVMVOXAVMS
    ZXAVOXAMAEHZFZMUREHZFZGVOAUREMUEXFAXHVNAEMUFEMDUDUGUHZRTUMVAXCMCUTUNZRUHVLWEVJWCEOOVKFOXEFZOVIEH
    FZGWCAVIEOUEXKAXLWBAEOUFXLOVHEHFZOXGFZGWBVHUREOUEXMVTXNWAXMOVGEHFZKVTVGEOUIXOVSEOCUDZUJUHEODUDZU
    GUHUGUHUORZUKUAAOVGURNEHZFZGZOHLZAXSLZGZJVLVCJAOXSUPYBVLYDVCYBWEVLYAWCOAAXTWBASZXTVSWANZWBXTXOXN
    NYFVGUREOUCXOVSXNWAXPXQTUHVSWAQUHUGUMXRUHAAYCVBYEVBYCECDUNRUGUKUAUQVAVFVCVCVAXCVFXJXCVMMVEFZNZMH
    LZVFXBYHMVMVMXAYGXDXAVOYGXIYGVOYGMABHFZMVDBHFZGVOAVDBMUEYJAYKVNABMUFBMDUDUGUHRUHTUMVFYIMCVEUNRUH
    UHVCSUKUA $.
$}

$( q10_542: PM *10.542, Vol. I (1910) p. 156; Lean PM.q10_542 at ind. $)
${
  $d p x $.
  $d p y $.
  $d ph x $.
  $d ps x $.
  $d ps y $.
  $d x y $.
  q10_542 $p |- ( ( fimp ph ( \ y . ( p -> ( ps y ) ) ) ) <-> ( p -> ( fimp ph ps ) ) ) $=
    ( wn wap wo tlam wfimp wb wi q10_541 v.x wall df-fimp cv-refl df-imp cv-sym cv-red0 cv-imp
    cv-all0 cv-trans cv-iff cv-mp )
    CAEZBDFZGZBHZIZUECDIZGZJCAUFKZBHZIZAUJKZJUEBCDLUIUNUKUOUIMCFZMUHFZKZMHNZUNMCUHOUSUPMUMFZKZMHNZUN
    URVAMUPUPUQUTUPPUGULBMULUGAUFQRSTUAUNVBMCUMORUBUBUOUKAUJQRUCUD $.
$}

$( q10_55: PM *10.55, Vol. I (1910) p. 156; Lean PM.q10_55 at ind. $)
${
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u x $.
  $d v x $.
  q10_55 $p |- ( ( ( ex ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ) /\ ( fimp ph ps ) ) <-> ( ( ex ph ) /\ ( fimp ph ps ) ) ) $=
    ( wap wa tlam wex wfimp t4_3 wb wi wall v.v t4_71 qiffMp t4_21 qsyl bt-imp0 cv-bap0 cv-imp
    cv-trans cv-sym bt-iff0 bt-and0 cv-and cv-iff cv-mp q10_11_27 v.u cv-cbv0 df-fimp cv-refl
    wfiff q10_281 df-fiff cv-all0 t5_32 ax-mp qiffTrans )
    ABDZACDZEZAFZGZBCHZEVEVDEZBGZVEEZVDVEIVFVEVGEZVHVEVDVGJZKZVFVIJZVEVBUTJZAFZLZVJUTVAKZAFZLZVOKVEV
    OKMVQVNMBDZMCDZKZVSVTEZVSJZKMVQDZMVNDZKWAVSWBJZWCWAWFVSVTNOWFWCVSWBPOQWAWDWCWEWDWAWDMUTAFZDZMVAA
    FZDZKWAUTVAAMRWHVSWJVTAMBSZAMCSZTUAUBWEWCWEMVCDZWHJWCVBUTAMUCWMWBWHVSWMWHWJEWBUTVAAMUDWHVSWJVTWK
    WLUEUAWKUFUAUBTUGUHVRVEVOVOVRUIBDZUICDZKZUIFZLZVEWRVRWPVPUIAAWQDAWNUIFDZAWOUIFDZKVPWNWOUIARWSUTW
    TVAUIABSUIACSTUAUJUBVEWRUIBCUKUBUAVOULTUGVCBUMZVJKVOVJKVCBUNXAVOVJVJXAUIVCDZWNJZUIFLZVOUIVCBUOXD
    WNWOEZWNJZUIFLZVOXCXFUIXBXEWNWNXBUIWGDZUIWIDZEXEUTVAAUIUDXHWNXIWOAUIBSZAUICSUEUAZWNULUFUPVOXGVMX
    FAUIUIVNDXBXHJXFVBUTAUIUCXBXEXHWNXKXJUFUAUJUBUAUAVJULTUGQVKVLVEVDVGUQOURVEVGIUSUS $.
$}

$( q10_56: PM *10.56, Vol. I (1910) p. 156; Lean PM.q10_56 at ind. $)
${
  $d ch v $.
  $d ch x $.
  $d ph v $.
  $d ph x $.
  $d ps v $.
  $d ps x $.
  $d v x $.
  q10_56 $p |- ( ( ( fimp ph ps ) /\ ( ex ( \ x . ( ( ph x ) /\ ( ch x ) ) ) ) ) -> ( ex ( \ x . ( ( ps x ) /\ ( ch x ) ) ) ) ) $=
    ( wfimp wap wa tlam wex wi wall q10_31 q10_28 v.v df-fimp bt-and0 cv-bap0 cv-and cv-trans
    cv-imp cv-all0 bt-imp0 cv-cbv0 cv-sym cv-refl cv-mp qsyl t3_31 ax-mp )
    BCEZABFZADFZGZAHZIZACFZULGZAHZIZJZJUJUOGUSJUJUMUQJZAHZKZUTABCDLUNUREZUTJVCUTJUNURMVDVCUTUTVDNUNF
    ZNURFZJZNHKZVCNUNUROVHNBFZNDFZGZNCFZVJGZJZNHKZVCVGVNNVEVKVFVMVENUKAHFZNULAHFZGVKUKULANPVPVIVQVJA
    NBQANDQZRSVFNUPAHFZVQGVMUPULANPVSVLVQVJANCQVRRSTZUAVCVOVAVNANNVBFVGVNUMUQANUBVTSUCUDSSUTUETUFUGU
    JUOUSUHUI $.
$}

$( q10_57: PM *10.57, Vol. I (1910) p. 156; Lean PM.q10_57 at ind. $)
${
  $d ch u $.
  $d ch v $.
  $d ch x $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d u v $.
  $d u x $.
  $d v x $.
  q10_57 $p |- ( ( fimp ph ( \ x . ( ( ps x ) \/ ( ch x ) ) ) ) -> ( ( fimp ph ps ) \/ ( ex ( \ x . ( ( ph x ) /\ ( ch x ) ) ) ) ) ) $=
    ( wap wo tlam wfimp wa wex wn wi t2_08 q10_51 qiffMp qandI t3_47 ax-mp wall v.v wb q10_29
    v.u df-fimp cv-refl cv-bor0 cv-bap0 cv-or cv-trans cv-sym cv-imp cv-all0 cv-bneg0 cv-neg
    cv-and cv-iff cv-mp t5_61 t3_26 qsyl t2_05 bt-imp0 bt-and0 q10_11_27 cv-cbv0 t5_6 ax-perm )
    BACEZADEZFZAGZHZABEZVIIAGJZBCHZFZVOVNFVLVNKZIZVOLZVLVPLZVRVLBVIKZAGZHZIZVOVLVLLZVQWCLZIVRWDLWEWF
    VLMVQWCABDNOPVLVQVLWCQRWDVMVJWAIZLZAGZSZVOWDWJBTCEZTDEZFZTGZHZBWLKZTGZHZIZVMAWNEZAWQEZIZLZAGSZUA
    WDWJUAABWNWQUBWSWDXDWJWOVLWRWCWOUCBEZUCWNEZLZUCGSZVLUCBWNUDXHXEUCVKEZLZUCGSZVLXGXJUCXEXEXFXIXEUE
    ZXFUCCEZUCDEZFZXIXFUCWKTGZEZUCWLTGZEZFXOWKWLTUCUFXQXMXSXNTUCCUGTUCDUGZUHUIXIXOXIUCVHAGZEZUCVIAGZ
    EZFXOVHVIAUCUFYBXMYDXNAUCCUGAUCDUGZUHUIUJUIUKULVLXKUCBVKUDUJUIUIWRXEUCWQEZLZUCGSZWCUCBWQUDYHXEUC
    WBEZLZUCGSZWCYGYJUCXEXEYFYIXLYFXNKZYIYFXSKYLWLTUCUMXSXNXTUNUIYIYLYIYDKYLVIAUCUMYDXNYEUNUIUJUIUKU
    LWCYKUCBWBUDUJUIUIUOXCWHAVMVMXBWGVMUEWTVJXAWAWTAXPEZAXREZFVJWKWLTAUFYMVHYNVITACUGTADUGZUHUIXAYNK
    WAWLTAUMYNVIYOUNUIUOUKULUPUQOWJVMVHLZAGZSZLWJVOLTWIYQTBEZWMWPIZLZYSWKLZLZTWIEZTYQEZLYTWKLUUCYTWK
    WPIZWKYTUUFWKWLUROWKWPUSUTYSYTWKVARUUAUUDUUBUUEUUDUUAUUDTVMAGEZTWGAGEZLUUAVMWGATVBUUGYSUUHYTATBU
    GZUUHTVKEZTWBEZIYTVJWAATVCUUJWMUUKWPUUJTYAEZTYCEZFWMVHVIATUFUULWKUUMWLATCUGZATDUGZUHUIUUKUUMKWPV
    IATUMUUMWLUUOUNUIUOUIUKUIUJUUEUUBUUEUUGUULLUUBVMVHATVBUUGYSUULWKUUIUUNUKUIUJUKUQVDWJWJYRVOWJUEYR
    XEXMLZUCGZSZVOUURYRUUPYPUCAAUUQEAXEUCGEZAXMUCGEZLYPXEXMUCAVBUUSVMUUTVHUCABUGUCACUGUKUIVEUJVOUURU
    CBCUDUJUIUKUQUTUTVSVTVLVNVOVFORVNVOVGUT $.
$}

$( q11_1: PM *11.1, Vol. I (1910) p. 159; Lean PM.q11_1 at ind, ind. $)
${
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d v x $.
  $d v z $.
  $d x y $.
  q11_1 $p |- ( ( all2 ph2 ) -> ( ( ph2 z ) w ) ) $=
    ( wall2 tap2 wall wap v.x tlam wi q10_1 v.y cv-eta0 cv-all0 df-all2 cv-sym cv-trans v.v
    cv-red0 cv-ball00 cv-bap2a cv-imp cv-mp qsyl )
    CDZACEZFZBUFGHCEZFZHIZFZAUJGZJUEUGJAUJKUKUEULUGUKLUHGLIFZHIFZUEUIUMHLUHMNUEUNHLCOPQULRUFGZRIFZUG
    ULARUHGZRIFZHIGZUPUIURHARUHMSUSAUQHIGZRIFUPUQHARTUTUORHRACUANQQUGUPRUFMPQUBUCBUFKUD $.
$}

$( q11_07: PM *11.07, Vol. I (1910) p. 159; Lean PM.q11_07 at ind, ind. $)
${
  $d i ph2 $.
  $d i t $.
  $d i x $.
  $d i y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_07.1 $e |- ( all2 ph2 ) $.
  q11_07 $p |- ( all2 ( \ y . ( \ x . ( ( ph2 x ) y ) ) ) ) $=
    ( tap2 wap tlam wall tlam2 wall2 v.v v.u q11_1 ax-mp cv-bap2a cv-sym cv-mp q10_11 cv-cbv0
    cv-ball00 cv-bap0 cv-all0 cv-trans v.i v.t cv-red0 cv-bl2 df-all2 )
    ABCEZFZBGHZAGZHZBBACEZFZAGIZJZKULKUNFZAGZHZKULFZLUSKLCEFZLUSFZCJVBDLKCMNVCVBAKLCOPQRUTKUIFZBGHZV
    AVEUTVDURBABKACOSPVAVEVAKUJAGZFZBGHVEUJAKBTVGVDBAKUIUAUBUCPUCQRUMUDUEUPEFZUDGHZUEGHZUQUMUEUIFZBG
    HZUEGHVJUKVLAUEUEULFUEVFFZBGHVLUJAUEBTVMVKBAUEUIUAUBUCSVLVIUEVLUEUDCEFZUDGHVIVKVNBUDBUEUDCOSVNVH
    UDVNUDUEUOBGFZAGFZVHVPVNVPUDUEUNFZAGFVNVOVQAUDBUEUNUAUFAUEUDCOUCPVHVPUOBAUEUDUGPUCUBUCUBUCUQVJUE
    UDUPUHPUCQ $.
$}

$( q11_11: PM *11.11, Vol. I (1910) p. 159; Lean PM.q11_11 at ind, ind. $)
${
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_11.1 $e |- ( ( ph2 z ) w ) $.
  q11_11 $p |- ( all2 ph2 ) $=
    ( v.y v.x tap2 wap tlam wall wall2 cv-bap0 cv-sym cv-mp q10_11 cv-ball00 cv-bap2a cv-all0
    cv-trans df-all2 )
    EFCGHZEIJFIZJZCKZAUBEACGZHZEIZJZAUBHZBUGBUEHZBUGHZDUKUJEBUELMNOUIUHUIAUAFIHZEIJUHUAFAEPULUFEFEAC
    QRSMNOUDUCFECTMN $.
$}

$( q11_12: PM *11.12, Vol. I (1910) p. 159; Lean PM.q11_12 at ind, ind. $)
${
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_12 $p |- ( ( all2 ( \ x . ( \ y . ( p \/ ( ( ph2 x ) y ) ) ) ) ) -> ( p \/ ( all2 ph2 ) ) ) $=
    ( tap2 wap wo tlam tlam2 wall2 wall wi v.v q10_12 cv-bor0 cv-bvac0 cv-bap0 cv-or cv-trans
    cv-cbv0 cv-sym cv-ball00 cv-bap2a cv-all0 v.u cv-refl cv-eta0 cv-red0 cv-imp cv-mp
    q10_11_27 v.t cv-bl2 df-all2 qsyl )
    BACBDEZFZGZCHZIZJZAUPKZGZBHZKZADJZGZUSKZBHZKZVELVAVELMVIVDABMDEZFZGZBHKZAVKKZGZLMVIFZMVDFZLABVKN
    VNVQVPVRVNACVKFZGZCHZKZVQWBVNVTVMCBBWAFBACHZFZBVSCHFZGVMAVSCBOWDAWEVLACBPCBVKQRSTUAVQWBVQMURBHZF
    ZCHKWBURBMCUBWGVTCWGMABHZFZMUQBHZFZGVTAUQBMOWIAWKVSABMPZBCMDUCRSUDSUASVPAUEVKFZUEHKZGZVRAAVOWNAU
    FZUEVKUGZRVRWOVRWIMVBBHFZGWOAVBBMOWIAWRWNWLWRMUEUPFZUEHKZBHFZWNVBWTBMUEUPUGZUHXAMWSBHFZUEHKWNWSB
    MUEUBXCWMUEBUEMDUCUDSSRSUASUIUJUKVJVAVEVEVJULUEUTEFZULHKZUEHKZVAVJACUEDEZFZGZCHZKZUEHKXFVHXKBUEU
    EVIFUEWFFZCHZKXKURBUECUBXLXICXLUEWHFZUEWJFZGXIAUQBUEOXNAXOXHABUEPBCUEDUCRSZUDSTXKXEUEXKAULXGFZGZ
    ULHKXEXIXRCULULXJFZULWCFZULXHCHFZGXRAXHCULOXTAYAXQACULPCULXGQRSZTXRXDULXRULXMFZXDYCXRYCXSXRXLXIC
    ULXPUHYBSUAXDYCURBCUEULUMUASUDSUDSVAXFUEULUTUNUASVEUFUIUJABVOMHZFZGZBHKZAYDKZGZLVEVGLABYDNYGVEYI
    VGYFVCBAAYEVBWPYEWTVBYEBWNMHZFZWTVOWNMBWQUHYKBWMMHFZUEHKWTWMMBUEUBYLWSUEMUEBDUCUDSSVBWTXBUASRUDA
    AYHVFWPYHYJKZVFVOWNMWQUDVFYMMUEDUNUASRUIUJUO $.
$}

$( q11_13: PM *11.13, Vol. I (1910) p. 159; Lean PM.q11_13 at ind, ind. $)
${
  $d i ps2 $.
  $d i t $.
  $d i z $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 z $.
  $d ps2 t $.
  $d ps2 w $.
  $d ps2 z $.
  $d t w $.
  $d t x $.
  $d t z $.
  $d u v $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v z $.
  $d w z $.
  q11_13.1 $e |- ( ( ph2 z ) w ) $.
  q11_13.2 $e |- ( ( ps2 z ) w ) $.
  q11_13 $p |- ( ( ( ph2 x ) y ) /\ ( ( ps2 x ) y ) ) $=
    ( tap2 wap v.v tlam wall v.u cv-bap0 cv-sym cv-mp ax-10.11 cv-ball00 cv-bap2a cv-all0
    cv-trans ax-10.1 ax-mp v.t v.i q10_13 )
    BAEIZJZBAFIZJZBKUHJZKLZJZUIUMMZUNAKNEIJZKLMNLZJZUOUQMURCUQKCEIZJZKLZMZCUQJZDVADUSJZDVAJZGVEVDKDU
    SOPQRVCVBVCCUPNLZJZKLMVBUPNCKSVGUTKNKCETUAUBPQRAUQUCUDURAVFJZKLMUOUPNAKSVHULKNKAETUAUBQBUMUCUDKB
    UHOQBUEUJJZUELZJZUKVJMZVKAUEUFFIJZUELMUFLZJZVLVNMVOCVNUECFIZJZUELZMZCVNJZDVRDVPJZDVRJZHWBWAUEDVP
    OPQRVTVSVTCVMUFLZJZUELMVSVMUFCUESWDVQUEUFUECFTUAUBPQRAVNUCUDVOAWCJZUELMVLVMUFAUESWEVIUEUFUEAFTUA
    UBQBVJUCUDUEBUJOQUG $.
$}

$( q11_14: PM *11.14, Vol. I (1910) p. 159; Lean PM.q11_14 at ind, ind. $)
${
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d v x $.
  $d v z $.
  $d x y $.
  q11_14 $p |- ( ( ( all2 ph2 ) /\ ( all2 ps2 ) ) -> ( ( ( ph2 z ) w ) /\ ( ( ps2 z ) w ) ) ) $=
    ( wall2 wa tap2 wall wap v.x tlam wi q10_14 v.y cv-eta0 cv-all0 df-all2 cv-sym cv-trans
    cv-and v.v cv-red0 cv-ball00 cv-bap2a cv-imp cv-mp qsyl )
    CEZDEZFZACGZHZADGZHZFZBUKIBUMIFJCGZHZJKZHZJDGZHZJKZHZFZAURIZAVBIZFZLUJUOLAURVBMVDUJVGUOUSUHVCUIU
    SNUPINKHZJKHZUHUQVHJNUPOPUHVIJNCQRSVCNUTINKHZJKHZUIVAVJJNUTOPUIVKJNDQRSTVEULVFUNVEUAUKIZUAKHZULV
    EAUAUPIZUAKHZJKIZVMUQVOJAUAUPOUBVPAVNJKIZUAKHVMVNJAUAUCVQVLUAJUAACUDPSSULVMUAUKORSVFUAUMIZUAKHZU
    NVFAUAUTIZUAKHZJKIZVSVAWAJAUAUTOUBWBAVTJKIZUAKHVSVTJAUAUCWCVRUAJUAADUDPSSUNVSUAUMORSTUEUFBUKUMMU
    G $.
$}

$( q11_2: PM *11.2, Vol. I (1910) p. 160; Lean PM.q11_2 at ind, ind. $)
${
  $d i ph2 $.
  $d i t $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j ph2 $.
  $d j u $.
  $d j v $.
  $d j w $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k ph2 $.
  $d k u $.
  $d k v $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_2 $p |- ( ( all2 ph2 ) <-> ( all2 ( \ y . ( \ x . ( ( ph2 x ) y ) ) ) ) ) $=
    ( wall2 tap2 wap tlam tlam2 v.w v.z wi v.v v.u q11_1 bt-imp0 cv-bvac0 cv-bap2a cv-imp
    cv-trans cv-red0 cv-bap0 cv-sym cv-bl2 cv-mp q11_11 q11_07 v.k v.j wall df-all2 cv-all0 wn
    wo q11_12 cv-bor0 cv-or df-imp ax-mp cv-refl v.t v.i cv-ball00 cv-cbv0 qiffI )
    CDZBBACEZFZAGZHZDZVEIIJCEZFZJGZHZDZKZVEVJKIVEVLKZJGZHZDZVPBBAJVQIGZHZEFZAGHZDZVTABWBLMWBVEMLCEZF
    ZKZMLWBEFZLMCNWHMLVRFZIGFZWIWKWHWKMVEIWFFZKZIGFZWHWJWMIMWJLVEJGZFZLVMFZKWMVEVLJLOWPVEWQWLVEJLPJI
    LCQRSTWNMVEIGZFZMWLIGFZKWHVEWLIMOWSVEWTWGVEIMPIMWFUARSSUBWIWKVQJILMUCUBSUDUEUFWEUGUHWDEFZUGGUIZU
    HGUIZVTUHUGWDUJXCUGUHVSEFZUGGUIZUHGUIZVTXBXEUHXAXDUGXAUGUHWCBGFZAGFZXDWCBAUHUGUCXHVEUHUGCEFZKZXD
    XHUGVEUHVFFZKZAGFZXJXGXLAUGXGUHBAVRFZIGFZBGFZXLWCXOBUHVQJIABUCTXPUHVEVGKZBGFZXLXOXQBUHXOBVEIVFFZ
    KZIGFZXQXNXTIBXNAWOFZAVMFZKXTVEVLJAOYBVEYCXSVEJAPJIACQRSTYABWRFZBXSIGFZKXQVEXSIBOYDVEYEVGVEIBPIB
    VFUARSSTXRUHVEBGFZUHVGBGFZKXLVEVGBUHOYFVEYGXKVEBUHPBUHVFUAZRSSSTXMUGVEAGFZUGXKAGFZKXJVEXKAUGOYIV
    EYJXIVEAUGPAUHUGCQZRSSXJUGUHWAFZJGFZXDYMXJYMUGVEUHVKFZKZJGFZXJYLYOJUGYLUHWRFZUHVLIGZFZKYOVEVLIUH
    OYQVEYSYNVEIUHPIUHVKUAZRSTYPUGWOFZUGYNJGZFZKXJVEYNJUGOUUAVEUUCXIVEJUGPJUHUGCQZRSSUBZXDYMVQIJUHUG
    UCUBZSSSUKUKVTXFUHUGVSUJUBZSSUDAVEULZBAVNEFZUMZBGHZDZUUHVOUMZKVTVPKUUHABVNUNUULVTUUMVPUULUGUHUUK
    EFZUGGUIZUHGUIZVTUHUGUUKUJUUPXFVTUUOXEUHUUNXDUGUUNUGUHUUJAGFZBGFZXDUUJABUHUGUCUURUUHXIUMZXDUURUG
    UUHUHBCEZFZUMZBGFZUUSUUQUVBBUGUUQUHUUHAGFZUHUUIAGFZUMUVBUUHUUIAUHUOUVDUUHUVEUVAUUHAUHPUVEUHBAYRF
    ZJGFZAGFZUVAUUIUVGAUHVLIJABUCTUVHUHAUUTFZAGZFUVAUVGUVIAUHUVGBAVKFZJGFUVIUVFUVKJBIAVKUATJABCQSTAU
    HUUTUASSUPSTUVCUGUUHBGFZUGUVABGFZUMUUSUUHUVABUGUOUVLUUHUVMXIUUHBUGPBUHUGCQUPSSUUSYMXDUUSXJYMXJUU
    SVEXIUQUBUUESUUFSSSUKUKUUGSSVPUUMVEVOUQUBRUDURVEVEVOVJVEUSZVOUGUHVNEFZUGGUIZUHGUIZVJUHUGVNUJUVQU
    GUHVIEFZUGGUIZUHGUIZVJUVPUVSUHUVOUVRUGUVOUGYSJGFZUVRVLIJUHUGUCUWAXIUVRUWAUUCXIYSYNJUGYTTUUDSXIUG
    YGAGFZUVRUWBXIUWBYJXIYGXKAUGYHTYKSUBUVRUWBVGBAUHUGUCUBSSSUKUKVJUVTUHUGVIUJUBSSZRUDVOVEKZVJVEKBVO
    UVIKZAGHZDZUWDBBAJMWGLGHZDZJICEZFZKZIGHZEFZAGHZDZUWGABUWMJAUVIBGZHZDZUWKKZIGHZDZUWMDZUTVAUXAUWSV
    AUTUWREFZKZVAUTUXAEFZUTVAUWRNUXEVAUTUWTJGZFZIGFZUXFUXEUWSUTVACEFZKZUXIUWSUWSUXDUXJUWSUSUXDVAUTUV
    JFZBGFZUXJUVIABUTVAUCUXMVAUTUUTFZBGFUXJUXLUXNBVAAUTUUTUATBUTVACQSSRUXIUXKUXIVAUWSUTUWJFZKZIGFZUX
    KUXHUXPIVAUXHUTUWSJGZFZUTUWKJGZFZKUXPUWSUWKJUTOUXSUWSUYAUXOUWSJUTPJUTUWJUARSTUXQVAUWSIGZFZVAUXOI
    GFZKUXKUWSUXOIVAOUYCUWSUYDUXJUWSIVAPIUTVACQRSSUBSUXFUXIUWTJIUTVAUCUBSUDUEUXBLMUXAEFZLGUIZMGZUIZU
    XCMLUXAUJUYHUGUHUWMEFZUGGUIZUHGUIZUXCUYHUWSUHWFFZKZLGZUIZUHGUIUYKUYFUYOMUHUHUYGFUHUYEMGFZLGUIUYO
    UYEMUHLVBUYPUYMLUYPUHLMUXGFZIGFZMGFZUYMUYEUYRMUHUWTJIMLUCTUYSUHUWSWGKZMGFZUYMUYRUYTMUHUYRLUWSMUW
    JFZKZIGFZUYTUYQVUCILUYQMUXRFZMUXTFZKVUCUWSUWKJMOVUEUWSVUFVUBUWSJMPJMUWJUARSTVUDLUYBFZLVUBIGFZKUY
    TUWSVUBILOVUGUWSVUHWGUWSILPIMLCQRSSTVUAUHUWSMGFZUHWGMGZFZKUYMUWSWGMUHOVUIUWSVUKUYLUWSMUHPMUHWFUA
    ZRSSSUKSVCUYOUYJUHUYOUWSXIKZUGGUIUYJUYMVUMLUGUGUYNFUGUWSLGFZUGUYLLGZFZKVUMUWSUYLLUGOVUNUWSVUPXIU
    WSLUGPLUHUGCQZRSVCVUMUYIUGVUMUGUHUWLJGZFZIGFZUYIVUMUWIXIKZVUTUWSUWIXIXIUWSLMUWREFZLGUIZMGZUIZUWI
    MLUWRUJVVEUGUHUWHEFZUGGUIZUHGUIZUWIVVEVUOUIZUHGUIZVVHVVCVVIMUHUHVVDFUHVVBMGFZLGUIVVIVVBMUHLVBVVK
    UYLLVVKUHLMUVJFZBGFZMGFZUYLVVBVVMMUHUVIABMLUCTVVNVUKUYLVVMWGMUHVVMLMUUTFZBGFWGVVLVVOBLAMUUTUATBM
    LCQSTVULSSUKSVCVVIVVGUHVVIXIUGGUIVVGUYLXILUGVUQVCXIVVFUGXIUGVUKLGFZVVFVVPXIVVPVUPXIVUKUYLLUGVULT
    VUQSUBVVFVVPWGMLUHUGUCUBSUKSUKSUWIVVHUHUGUWHUJUBSSXIUSRVUTVVAVUTUGUWIUHUWJFZKZIGFZVVAVUSVVRIUGVU
    SUHUWIJGZFZUHUXTFZKVVRUWIUWKJUHOVWAUWIVWBVVQUWIJUHPJUHUWJUARSTVVSUGUWIIGZFZUGVVQIGFZKVVAUWIVVQIU
    GOVWDUWIVWEXIUWIIUGPIUHUGCQRSSUBSUYIVUTUWLJIUHUGUCUBSUKSUKSUXCUYKUHUGUWMUJUBSSUDUFUWPUGUHUWOEFZU
    GGUIZUHGUIZUWGUHUGUWOUJVWHUGUHUWFEFZUGGUIZUHGUIZUWGVWGVWJUHVWFVWIUGVWFUGUHUWNBGFZAGFZVWIUWNBAUHU
    GUCVWMUWIUGUHCEZFZKZVWIVWMUGUWIAVWNFZKZAGFZVWPVWLVWRAUGVWLUHBAVURFZIGFZBGFZVWRUWNVXABUHUWLJIABUC
    TVXBUHUWIUVIKZBGFZVWRVXAVXCBUHVXABUWIAUWJFZKZIGFZVXCVWTVXFIBVWTAVVTFZAUXTFZKVXFUWIUWKJAOVXHUWIVX
    IVXEUWIJAPJAUWJUARSTVXGBVWCFZBVXEIGFZKVXCUWIVXEIBOVXJUWIVXKUVIUWIIBPIABCQRSSTVXDUHUWIBGFZUHUWQFZ
    KVWRUWIUVIBUHOVXLUWIVXMVWQUWIBUHPBAUHCQZRSSSTVWSUGUWIAGFZUGVWQAGFZKVWPUWIVWQAUGOVXOUWIVXPVWOUWIA
    UGPAUGVWNUAZRSSVWPUGUHUWEBGFZAGFZVWIVWPVOVWOKZVXSUWIVOVWOVWOUWIJIUWHEFZJGUIZIGZUIZVOIJUWHUJVYDLM
    VNEFZLGUIZMGZUIZVOVYDVVJVYHVYDUUBUIZUHGUIVVJVYBVYIIUHUHVYCFUHVYAIGFZJGUIVYIVYAIUHJVBVYJYNJVYJUHJ
    IVUJFZLGFZIGFZYNVYAVYLIUHWGMLIJUCTVYMYSYNVYLVLIUHVYLJWLLGFVLVYKWLLJMIWFUATLIJCQSTYTSSUKSVCVYIVVI
    UHVVIVYIUYLYNLJLUHJCQVCUBUKSVYHVVJVYFVVIMUHUHVYGFUHVYEMGFZLGUIVVIVYEMUHLVBVYNUYLLVYNUHLMYRFZJGFZ
    MGFZUYLVYEVYPMUHVLIJMLUCTVYQVUKUYLVYPWGMUHVYPLMVKFZJGFWGVYOVYRJLIMVKUATJMLCQSTVULSSUKSVCUBSVOVYH
    MLVNUJUBSSVWOUSRVXSVXTVXSUGVOVWQKZAGFZVXTVXRVYSAUGVXRUHVOBGFZVXMKVYSVOUVIBUHOWUAVOVXMVWQVOBUHPVX
    NRSTVYTUGVOAGFZVXPKVXTVOVWQAUGOWUBVOVXPVWOVOAUGPVXQRSSUBZSVWIVXSUWEBAUHUGUCUBZSSSUKUKUWGVWKUHUGU
    WFUJUBZSSUDAVOULZVGUMZBGHZDZWUFVEUMZKUWGUWDKWUFABCUNWUIUWGWUJUWDWUIUGUHWUHEFZUGGUIZUHGUIZUWGUHUG
    WUHUJWUMVWKUWGWULVWJUHWUKVWIUGWUKUGUHWUGAGFZBGFZVWIWUGABUHUGUCWUOWUFVWOUMZVWIWUOUGWUFBVWNFZUMZBG
    FZWUPWUNWURBUGWUNUHWUFAGFZUHVHFZUMWURWUFVGAUHUOWUTWUFWVAWUQWUFAUHPABUHCQUPSTWUSUGWUFBGFZUGWUQBGF
    ZUMWUPWUFWUQBUGUOWVBWUFWVCVWOWUFBUGPBUGVWNUAUPSSWUPVXSVWIWUPVXTVXSVXTWUPVOVWOUQUBWUCSWUDSSSUKUKW
    UESSUWDWUJVOVEUQUBRUDURVOVJVEVEUWCUVNRUDVD $.
$}

$( q11_21: PM *11.21, Vol. I (1910) p. 160; Lean PM.q11_21 at ind, ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i ph3 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j ph3 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k ph3 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d ph3 t $.
  $d ph3 u $.
  $d ph3 v $.
  $d ph3 x $.
  $d ph3 y $.
  $d ph3 z $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_21 $p |- ( ( all3 ph3 ) <-> ( all3 ( \ y . ( \ z . ( \ x . ( ( ( ph3 x ) y ) z ) ) ) ) ) ) $=
    ( wall3 tap3 tap2 wall tlam tlam2 wall2 wap tlam3 v.u v.v wb q11_2 v.i v.t df-all2 v.j v.k
    cv-bl2 cv-red0 cv-eta0 cv-ball00 cv-bap3a cv-all0 cv-trans cv-bap0 cv-cbv0 cv-bap2a cv-sym
    df-all3 cv-iff cv-mp q10_11_271 cv-bl3 qiffTrans )
    DEZBBADFZGZHZAIJZKZBCCVBLZAIJMZEZNONDFGZHZOIJZKZBBAVKGLZAIJZKZPUTVEPABVKQVLUTVOVEVLRSVKGLZRIZHZS
    IHZUTSRVKTVSRNRSDFZGLZNIZJZKZSIHZUTVRWDSVRUAOWCGLZUAIHZOIZHZWDVRUAUBVTGZLZUAIHZUBIHZWIVRNWJLZNIH
    ZUBIHWMVPWORUBUBVQLUBRSVJNIZLZOILZRILZWOVPWRRUBVJNOSRUCUDWSUBWBHZRILZWOWRWTRUBWRRROVTGZLZRIHZOIL
    ZWTWQXDORWQSRVILZRIHZNILZXDVJXGNSRVIUEUDXHSXFNILZRIHXDXFNSRUFXIXCRNOSRDUGUHUIUIUDXERNXBLZNIZHZOI
    LZWTXDXLORXCXJRNRNXBUJUKUDXMRXJOILZNIHWTXJORNUFXNWANONRVTULUHUIUIUIUDXAUBWARIZLZNIHWOWARUBNUFXPW
    NNRNUBVTULUHUIUIUIUKWOWLUBWLWOWKWNUANUANWJUJUKUMUHUIWIWMWGWLOUBUBWHLUBWFOILZUAIHWLWFOUBUAUFXQWKU
    AXQUBUAOXOLZNILZOILZWKWFXSOUBWARNOUAUCUDXTUBUAXBLZOILWKXSYAOUBXSUAXKLZYAXRXJNUARNOVTULUDNUAXBUJZ
    UIUDOUAUBVTULUIUIUHUIUKUMUIWDWIOUAWCTUMUIUHUTWESRNDUNUMUIUIVORSVNGLZRIHZSIHZVESRVNTYFRSVDGLZRIHZ
    SIHZVEYEYHSYDYGRYDRSVMBILZAILZYGVMBASRUCYKNSRDFZGLZNIHZYGYKRNSVAGLZNIHZAILZYNYJYPARYJSBAWPLZOILZ
    BILZYPVMYSBSVJNOABUCUDYTSSVBLZSIHZBIZLZYPYSUUBBSYSBSOVAGZLZSIHZOILZUUBYRUUGOBYRASVILZSIHZNILZUUG
    VJUUJNASVIUEUDUUKAUUINILZSIHUUGUUINASUFUULUUFSNOASDUGUHUIUIUDUUHBUUFOILZSIHUUBUUFOBSUFUUMUUASOSB
    VAULUHUIUIUDUUDSNVBLZNIHZBILZYPUUBUUOBSUUAUUNSNSNVBUJUKUDUUPSUUNBILZNIHYPUUNBSNUFUUQYONBNSVAULUH
    UIZUIUIUIUDYQRYOAILZNIHYNYOARNUFUUSYMNASRNDUGUHUIZUIYNRSVCBIZLZAILZYGUVCYNUVCYQYNUVBYPARUVBUUPYP
    VCUUOBSNVBUEUDUURUIUDUUTUIUMYGUVCVCBASRUCUMUIUIUIUHUHVEYISRVDTUMUIUIUOUPABDFZGZHZBIHZAIZHZBBACDF
    GZLZCIJZKZAIZHZPVEVHPOUVHUVNNCVILZCIJZKZBBAUVQGLZAIJZKZPOUVHLZOUVNLZPABUVQQUVRUWBUWAUWCUVRNOUVDG
    LZNIHZBIZHZUWBUVRRSUVQGLZRIHZSIHZUWGSRUVQTUWJXLSIHZUWGUWIXLSUWIXDXLUWHXCRUWHRSUVPNIZLZCILZXCUVPN
    CSRUCUWNRCXBLZCILXCUWMUWOCRNOSCDUGUDCRXBUJUIUIUHXLXDXJXCNRNRXBUJUKUMUIUHUWGUWKUWEXLBSSUWFLSUWDBI
    LZNIHXLUWDBSNUFUWPXJNBOSNDUGUHUIUKUMUIUIUWBUWGUWBOUVFAIZLZBIHUWGUVFAOBUFUWRUWEBUWRONUVELZNIHZAIL
    ZUWEUVFUWTAONUVEUEUDUXAOUWSAILZNIHUWEUWSAONUFUXBUWDNANOUVDULUHUIUIUHUIUMUIUWAXJSIHZNIZHZUWCUWARS
    UVTGLZRIHZSIZHZUXESRUVTTUXIYASIHZUAIHZUXEUXIUAOYLGZLZRIHZUAIHUXKUXGUXNSUAUAUXHLUAUXFSILZRIHUXNUX
    FSUARUFUXOUXMRUXOUARSUVSBILZAILZSILZUXMUXFUXQSUAUVSBASRUCUDUXRUASUXLLZSILUXMUXQUXSSUAUXQRUUFAILU
    XSUXPUUFARUXPSBAUWLLZCILZBILZUUFUVSUYABSUVPNCABUCUDUYBSBUUELZBILUUFUYAUYCBSUYABCUUELZCILUYCUXTUY
    DCBNOACDUGUDCBUUEUJUIUDBSUUEUJUIUIUDAORSDUGUIUDSUAUXLUJUIUIUHUIUKUXNUXJUAUXJUXNYAUXMSRSORUADUGUK
    UMUHUIUXEUXKUXCUXJNUAUAUXDLYBSIHUXJXJNUASUFYBYASYCUHUIUKUMUIUIUWCUXEUWCOSNUVLGLZSIHZNIZHZAIZLZUX
    EUVMUYHAONSUVLTZUDUYJOUYFAILZNIHUXEUYFAONUFUYLUXCNUYLOUYEAILZSIHUXCUYEAOSUFUYMXJSUYMOSNUVKBILZCI
    LZAILZXJUYEUYOAOUVKBCNSUCZUDUYPONAVTGZLZAILXJUYOUYSAOUYOSNUVJLZCILUYSUYNUYTCSBNUVJUJUDCASNDUGUIZ
    UDANOVTULUIUIUHUIUHUIUIUMUIUOUPUQUVIVEUVOVHUVISNVDGLZSIZHZNIHZVEUVISNUVDGLZSIHZBIZHZNIHVUEUVGVUI
    ANNUVHLNUWQLZBIHVUIUVFANBUFVUJVUGBVUJNSUVELZSIHZAILZVUGUVFVULANSUVEUEUDVUMNVUKAILZSIHVUGVUKANSUF
    VUNVUFSASNUVDULUHUIUIUHUIUKVUIVUDNVUIUANYLGZLZUAIHZRIHZVUDVUISVUOLZSIZHZRIHVURVUGVVABRRVUHLRVUFB
    ILZSIHVVAVUFBRSUFVVBVUSSBNRSDUGUHUIUKVVAVUQRVUQVVAVUPVUSUASUASVUOUJUKUMUHUIVUDVURVUBVUQSRRVUCLRS
    NUVALZAILZSILZVUQVUBVVDSRVCBANSUCUDVVERRNVTGZLZRIZHZSILZVUQVVDVVISRVVDSSNVAGZLZSIHZAILZVVIVVCVVM
    ASVVCNUUCLZVVMVCUUBBNSVBUEUDVVONUUABILZSIHVVMUUABNSUFVVPVVLSBSNVAULUHUIUIUDVVNSRVVKLZRIHZAILZVVI
    VVMVVRASVVLVVQSRSRVVKUJUKUDVVSSVVQAILZRIHVVIVVQASRUFVVTVVGRANSRDUGUHUIUIUIUDVVJRUAVVFLZUAIHZSILZ
    VUQVVIVWBSRVVGVWARUARUAVVFUJZUKUDVWCRVWASIZLZUAIHVUQVWASRUAUFVWFVUPUASNRUADUGUHUIUIUIUIUKUMUIUHU
    IVEVUENSVDTUMUIUVOSRSNVGFGLZRIJZKZNIHZVHUVOVVGSIHZRIZHZNIHVWJUVMVWMANNUVNLNUYILZVWMUVMUYHANUYKUD
    VWNNRUYRLZSIHZRIHZAILZVWMUYHVWQANUYFVWPNRRUYGLRUYENILZSIHVWPUYENRSUFVWSVWOSVWSRUYONILZVWOUYEUYON
    RUYQUDVWTRUYSNILVWOUYOUYSNRVUAUDNRUYRUJUIUIUHUIUKUDVWRNVWPAILZRIHVWMVWPANRUFVXAVWKRVXANVWOAILZSI
    HVWKVWOANSUFVXBVVGSARNVTULUHUIUHUIUIUIUKVWMVWINVWMUBUAVWHGLZUBIHZUAIHZVWIVWMVWEHZUAIHVXEVWKVXFRU
    AUAVWLLUAVVHLZSIHVXFVVGRUASUFVXGVWASVWDUHUIUKVXFVXDUAVXFUANUBDFGLZUBIHVXDVWAVXHSUBSNUBUADUGUKVXH
    VXCUBVXHUBUAVWGSILZRILZVXCVXJVXHVXJUBVUPRILVXHVXIVUPRUBVXIUARSCNVFBILZAIJGLZSILZVUPVWGVXLSUAVFBC
    ARNSURUDVXMUARSVXKCILZAILZSILZVUPVXLVXOSUAVXKCASRUCUDVXPUAVUTLVUPVXOVUSSUAVXORVVLAILVUSVXNVVLARV
    XNSCVVKLZCILVVLVXKVXQCSBCNVAULUDCSVVKUJUIUDANRSDUGUIUDSUAVUOUJUIUIUIUDRNUBUADUGUIUMVXCVXJVWGSRUA
    UBUCUMUIUHUIUHUIVWIVXEUAUBVWHTUMUIUHUIVHVWJNSRVGUNUMUIUOUPUS $.
$}

$( qex_transp: a lemma of the Lean repository; Lean PM.qex_transp at ind. $)
${
  $d ph x $.
  qex_transp $p |- ( ( ex ph ) <-> -. ( all ( \ x . -. ( ph x ) ) ) ) $=
    ( wap wn tlam wall wex wb q10_252 qiffSymm t4_12 qiffMp ax-mp )
    ABCDAEFZBGZDZHZONDHZPNABIJQRNOKLM $.
$}

$( q11_22: PM *11.22, Vol. I (1910) p. 160; Lean PM.q11_22 at ind, ind. $)
${
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_22 $p |- ( ( ex2 ph2 ) <-> -. ( all2 ( \ x . ( \ y . -. ( ( ph2 x ) y ) ) ) ) ) $=
    ( wex2 tap2 wex wn tlam wall wap tlam2 wall2 v.v wb qex_transp v.u df-ex v.t v.i cv-bneg0
    cv-red0 cv-bap0 cv-neg cv-trans cv-cbv0 cv-ball00 cv-bap2a cv-all0 cv-sym df-ex2 cv-iff
    cv-mp q10_252 q10_11_271 cv-refl cv-bl2 df-all2 qiffNeg qiffTrans )
    CDZACEZFZGZAHZIZGZABVAJZGZBHZKZLZGMCEZFZMHZFZAVNJZGZAHIZGZNUTVFNAVNOVOUTVSVFVOPVNJZGZPHZIZGZUTPV
    NQWDMPCEZJMHZFZPHZFZUTWDRWHJZGZRHIZGZWIWCWLWCSRCEJZGZSHIZGZGZRHIWLWAWRPRRWBJRVTPHJZGWRVTPRTWSWQW
    SRRWEJZGZRHZIZGZPHJZWQVTXDPRVTPPVLJZGZPHZIZGZMHZJZXDVMXJMPPVLQZUAXLPXIMHZJZGXDXIMPTXOXCXOPRVLJZG
    ZRHIZMHJZXCXIXRMPXGXQPRRXHJRXFPHJZGXQXFPRTXTXPPRVLUBUCUDUEUAXSPXQMHJZRHIXCXQMPRUFYAXARYAPXPMHJZG
    XAXPMPTYBWTMRPCUGUCUDUHUDUDUCUDUDUAXERXCPHJZGWQXCPRTYCWPYCRSWEJZGZSHIZPHJZWPXCYFPRXAYERSSXBJSWTR
    HJZGYEWTRSTYHYDRSWEUBZUCUDUEUAYGRYEPHJZSHIWPYEPRSUFYJWOSYJRYDPHJZGWOYDPRTYKWNPSRCUGUCUDUHUDZUDUC
    UDUDUCUDUEWRWKRWQWJWJWQWJRRWFJZGZRHZIZGZPHJZWQWGYQPRRWFQUAYRRYPPHJZGWQYPPRTYSWPYSYGWPYPYFPRYNYER
    SSYOJSYMRHJZGYEYMRSTYTYDYTYHYDYMWTRSMRWEUBUAYIUDUCUDUEUAYLUDUCUDUDUIUCUHUDUCWIWMRWHQUIUDUTWIPMCU
    JUIUDUDVRVEVQVCAVPVBVPPVAJZGZPHIZGZVBVPAXKJZUUDVMXJMAXMUAUUEAXNJZGUUDXIMATUUFUUCUUFAXGMHJZPHIUUC
    XGMAPUFUUGUUBPUUGAXFMHJZGUUBXFMATUUHUUAMPACUGUCUDUHUDUCUDUDVBUUDPVAQZUIUDUCUHUCUKULVEVKVEVIIZAHZ
    IZNVEVKNMVDUUKVMGZAVLJZGZAHIZNMVDJZMUUKJZNAVLUMUUMUUQUUPUURUUMXJGZUUQVMXJXMUCUUQUUSUUQMVBAHJZGUU
    SVBAMTUUTXJUUTMUUDAHJZXJVBUUDAMUUIUAUVAMUUCAHJZGXJUUCAMTUVBXIUVBMUUBAHJZPHIXIUUBAMPUFUVCXGPUVCMU
    UAAHJZGXGUUAAMTUVDXFAPMCUGUCUDUHUDUCUDUDUCUDUIUDUUPBVLJZGZBHZIZUURUVHUUPUVFUUOBAAUVGJAUVEBHJZGUU
    OUVEBATUVIUUNBAVLUBUCUDUEUIUURUVHUURMVHAHZJZBHIUVHVHAMBUFUVKUVFBUVKMVGAHZJZGUVFVGAMTUVMUVEABMCUG
    UCUDUHUDUIUDUKULUNVEVEUULVKVEUOUULRPVJEJZRHIZPHIZVKUULBWEJZGZBHZIZPHIUVPUUJUVTAPPUUKJPUVJJZBHZIU
    VTVHAPBUFUWAUVRBUWAPUVLJZGUVRVGAPTUWCUVQABPCUGUCUDZUHUDUEUVTUVOPUVTXCUVOUVRXABRRUVSJZRUVQBHJZGXA
    UVQBRTUWFWTBRWEUBUCUDZUEXAUVNRXARUWBJZUVNUWHXAUWHUWEXAUWAUVRBRUWDUAUWGUDUIUVNUWHVHABPRUPUIUDUHUD
    UHUDVKUVPPRVJUQUIUDUKULURUS $.
$}

$( q11_23: PM *11.23, Vol. I (1910) p. 160; Lean PM.q11_23 at ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_23 $p |- ( ( ex2 ph2 ) <-> ( ex2 ( \ y . ( \ x . ( ( ph2 x ) y ) ) ) ) ) $=
    ( wex2 tap2 wap wn tlam tlam2 wall2 q11_22 v.u v.v wb q11_2 v.i v.t wall df-all2 cv-bl2
    cv-bneg0 cv-bap2a cv-neg cv-trans cv-red0 cv-bap0 cv-sym cv-all0 cv-iff cv-mp qiffNeg wex
    df-ex2 v.j df-ex v.k cv-cbv0 cv-ball00 qiffSymm qiffTrans )
    CDABACEZFZGZBHZIZJZGZBVBAHZIZDZABCKVGBVCAHZIZJZGZVJVFVMLMLCEFZGZMHIZJZBBAVQEFZAHIZJZNVFVMNABVQOV
    RVFWAVMVRPQVQEFZPHRZQHRZVFQPVQSWDPQVEEFZPHRZQHRZVFWCWFQWBWEPWBPQVPLHZFZMHFZWEVPLMQPTWJPQCEZFZGZW
    EWJPMWKFZGZMHFZWMWIWOMPWIQVOLHZFZGWOVOLQUAWRWNLMQCUBUCUDUEWPPWNMHFZGWMWNMPUAWSWLMPWKUFUCUDUDWMPQ
    VKFZBHFZWEXAWMXAPBWKFZGZBHFZWMWTXCBPWTQVHFZGXCVBAQUAXEXBABQCUBUCUDUEXDPXBBHFZGWMXBBPUAXFWLBPWKUF
    UCUDUDUGWEXAVCABQPTUGUDUDUDUHUHVFWGQPVESUGUDUDWAPQVTEFZPHRZQHRZVMQPVTSXIPQVLEFZPHRZQHRZVMXHXKQXG
    XJPXGPQVSBHFZAHFZXJVSBAQPTXNQPCEFZGZXJXNPQVAFZGZAHFZXPXMXRAPXMQBAWHFZMHFZBHFZXRVSYABQVPLMABTUEYB
    QVDFZXRYAVCBQYABMVAFZGZMHFZVCXTYEMBXTAWQFZGYEVOLAUAYGYDLMACUBUCUDUEYFBYDMHFZGVCYDMBUAYHVBMBVAUFU
    CUDUDUEYCQVBBHZFZGXRVBBQUAYJXQBQVAUFUCUDZUDUDUEXSPXQAHFZGXPXQAPUAYLXOAQPCUBUCUDZUDXPPYCAHFZXJYNX
    PYNXSXPYCXRAPYKUEYMUDUGXJYNVCBAQPTUGUDZUDUDUHUHVMXLQPVLSUGZUDUDUIUJUKVJVNLLMCEZFZMHIZDZABAYSEFZG
    ZBHIZJZGZNVJVNNABYSKYTVJUUEVNYTPQYSEFZPHZULZQHZULZVJQPYSUMUUJUNUUIFZGZUNHZRZGZVJUNUUIUOUUOQUNVIE
    FZQHZULZUNHZULZVJUUOPUUSFZGZPHZRZGZUUTUUNUVDUUNUPYQFZGZMHRZGZGZUPHRZUVDUULUVJUNUPUPUUMFUPUUKUNHF
    ZGUVJUUKUNUPUAUVLUVIUVLUPUNUPCEZFZGZUPHZRZGZUNHFZUVIUUKUVRUNUPUUKUNUNUUGFZGZUNHZRZGZQHFZUVRUUHUW
    DQUNUNUUGUOUEUWEUNUWCQHFZGUVRUWCQUNUAUWFUVQUWFUNQUVMFZGZUPHRZQHFZUVQUWCUWIQUNUWAUWHUNUPUPUWBFUPU
    VTUNHFZGUWHUVTUNUPUAUWKUWGUWKUPQUNCEFZUNHFUWGUVTUWLUNUPUVTUNPQYRLHZFZMHFZPHFZUWLUUFUWOPUNYRLMQPT
    UEUWPUNXOPHFUWLUWOXOPUNUWOPQYQFZMHFXOUWNUWQMPLQYQUFUEMQPCUBUDUEPQUNCUBUDUDUEUNQUPCUBUDUCUDUQUEUW
    JUNUWHQHFZUPHRUVQUWHQUNUPURUWRUVOUPUWRUNUWGQHFZGUVOUWGQUNUAUWSUVNQUNUVMUFUCUDUHUDUDUCUDUDUEUVSUP
    UVQUNHFZGUVIUVQUNUPUAUWTUVHUWTUPUNYQFZGZMHRZUNHFZUVHUVQUXCUNUPUVOUXBUPMMUVPFMUVNUPHFZGUXBUVNUPMU
    AUXEUXAUPUNMCUBUCUDUQUEUXDUPUXBUNHFZMHRUVHUXBUNUPMURUXFUVGMUXFUPUXAUNHZFZGUVGUXAUNUPUAUXHUVFUNUP
    YQUFUCUDUHUDUDUCUDUDUCUDUQUVDUVKUVBUVJPUPUPUVCFUPUVAPHFZGUVJUVAPUPUAUXIUVIUXIUPPYQFZGZMHRZGZPHFZ
    UVIUVAUXMPUPUVAPMUUQFZGZMHRZGZUNHFZUXMUURUXRUNPMUUQUOUEUXSPUXQUNHFZGUXMUXQUNPUAUXTUXLUXTPUXPUNHF
    ZMHRUXLUXPUNPMURUYAUXKMUYAPUXOUNHFZGUXKUXOUNPUAUYBUXJUYBPUXGFUXJUXOUXAUNPUXOMQUNYIFZAHFZQHFZUXAU
    UPUYDQMVBBAUNQTUEUYEMUNWKFZQHFUXAUYDUYFQMUYDQUNVAFZAHFUYFUYCUYGAQBUNVAUFUEAUNQCUBUDUEQUNMCUBUDUD
    UEUNPYQUFUDUCUDUHUDUCUDUDUEUXNUPUXLPHFZGUVIUXLPUPUAUYHUVHUYHUPUXKPHFZMHRUVHUXKPUPMURUYIUVGMUYIUP
    UXJPHFZGUVGUXJPUPUAUYJUVFPUPYQUFUCUDUHUDUCUDUDUCUDUQUGUDUCUUTUVEPUUSUOUGUDVJUUTUNQVIUMUGUDUDUDUU
    DVMUUDPQUUCEFZPHRZQHRZVMQPUUCSUYMXLVMUYLXKQUYKXJPUYKPQUUBAHFZBHFZXJUUBABQPTUYOXPXJUYOPQBCEZFZGZB
    HFZXPUYNUYRBPUYNQUUAAHFZGUYRUUAAQUAUYTUYQUYTQBAUWMFZMHFZAHFZUYQUUAVUBAQYRLMABTUEVUCQAUYPFZAHFUYQ
    VUBVUDAQVUBBAYQFZMHFVUDVUAVUEMBLAYQUFUEMABCUBUDUEAQUYPUFUDUDUCUDUEUYSPUYQBHFZGXPUYQBPUAVUFXOBQPC
    UBUCUDUDYOUDUDUHUHYPUDUDUCUIUJUSUTUT $.
$}

$( q10_11_281: a lemma of the Lean repository; Lean PM.q10_11_281 at ind. $)
${
  $d ph x $.
  $d ph y $.
  $d ps x $.
  $d ps y $.
  $d x y $.
  q10_11_281.1 $e |- ( ( ph x ) <-> ( ps x ) ) $.
  q10_11_281 $p |- ( ( ex ph ) <-> ( ex ps ) ) $=
    ( v.y wap wb tlam wall wex bt-iff0 cv-bap0 cv-iff cv-trans cv-sym cv-mp q10_11 wfiff wi
    q10_281 df-fiff cv-refl cv-imp ax-mp )
    EBFZECFZGEHZIZBJCJGZAUGABFZACFZGZAUGFZDUMULUMAUEEHFZAUFEHFZGULUEUFEAKUNUJUOUKEABLEACLMNOPQBCRZUI
    SUHUISBCTUPUHUIUIEBCUAUIUBUCPUD $.
$}

$( q11_24: PM *11.24, Vol. I (1910) p. 160; Lean PM.q11_24 at ind, ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i m $.
  $d i n $.
  $d i ph3 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j ph3 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k m $.
  $d k n $.
  $d k ph3 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d m n $.
  $d m ph3 $.
  $d m t $.
  $d m u $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph3 $.
  $d n t $.
  $d n u $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph3 t $.
  $d ph3 u $.
  $d ph3 v $.
  $d ph3 x $.
  $d ph3 y $.
  $d ph3 z $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_24 $p |- ( ( ex3 ph3 ) <-> ( ex3 ( \ y . ( \ z . ( \ x . ( ( ( ph3 x ) y ) z ) ) ) ) ) ) $=
    ( wex3 tap3 tap2 wex tlam tlam2 wex2 wap tlam3 v.u v.v wb q11_23 v.i v.t df-ex2 v.j wn wall
    df-ex v.n v.m v.k cv-bneg0 cv-red0 cv-bl2 cv-bap0 cv-neg cv-trans cv-cbv0 cv-ball00
    cv-bap3a cv-all0 cv-bap2a cv-sym df-ex3 cv-iff cv-mp q10_11_281 cv-bl3 qiffTrans )
    DEZBBADFZGZHZAIJZKZBCCVHLZAIJMZEZNONDFZGZHZOIJZKZBBAVRGLZAIJZKZPVFVKPABVRQVSVFWBVKVSRSVRGLZRIZHZ
    SIZHZVFSRVRTWGUAWFLZUBZUAIZUCZUBZVFUAWFUDWLSRSUADFZGZLZRIJZKZUAIZHZVFWLNWRLZUBZNIZUCZUBZWSWKXCWK
    UEUFUGDFZGLZUBZUEIUCZUBZUBZUFIZUCZUBZUBZUGIUCZXCWKNSXEGZLZUBZNIUCZUBZUBZSIZUCZUBZUBZUGIUCXOWIYEU
    AUGUGWJLUGWHUAILZUBYEWHUAUGUHYFYDYFUGNUGWMGLZUBZNIUCZUBZUBZUGIZUCZUBZUAILZYDWHYNUAUGWHUAUAWDLZUB
    ZUAIZUCZUBZSILZYNWEYTSUAUAWDUDUIUUAUAYSSILZUBYNYSSUAUHUUBYMUUBUANUGSDFZGLZUBZNIUCZUBZUBZUGIUCZSI
    LZYMYSUUISUAYQUUHUAUGUGYRLUGYPUAILZUBUUHYPUAUGUHUUKUUGUUKUGNUAUUCGZLZUBZNIZUCZUBZUAILZUUGYPUUQUA
    UGYPUARSVQNIZLZOILZRILZUUQWCUVARUAVQNOSRUJUIUVBUANRUUCGZLZUBZNIUCZUBZRILZUUQUVAUVGRUAUVARROUUCGZ
    LZUBZRIZUCZUBZOILZUVGUUTUVNORUUTSSVPLZUBZSIZUCZUBZNIZLZUVNVQUVTNSSVPUDZUIUWBSUVSNIZLZUBUVNUVSNSU
    HUWEUVMUWESRVPLZUBZRIUCZNILZUVMUVSUWHNSUVQUWGSRRUVRLRUVPSILZUBUWGUVPSRUHUWJUWFSRVPUKULUMUNUIUWIS
    UWGNILZRIUCUVMUWGNSRUOUWKUVKRUWKSUWFNILZUBUVKUWFNSUHUWLUVJNOSRDUPULUMUQUMUMULUMUMUIUVORUVMOILZUB
    UVGUVMORUHUWMUVFUWMRNUVILZUBZNIUCZOILZUVFUVMUWPORUVKUWORNNUVLLNUVJRIZLZUBUWOUVJRNUHUWSUWNRNUVIUK
    ULUMUNUIUWQRUWOOILZNIUCUVFUWOORNUOUWTUVENUWTRUWNOILZUBUVEUWNORUHUXAUVDONRUUCURULUMUQUMUMULUMUMUI
    UVHUAUVFRILZUBUUQUVFRUAUHUXBUUPUXBUAUVERILZNIUCUUPUVERUANUOUXCUUNNUXCUAUVDRILZUBUUNUVDRUAUHUXDUU
    MRNUAUUCURULUMUQUMULUMUMUMUIUURUGUUPUAILZUBUUGUUPUAUGUHUXEUUFUXEUGUUNUAILZNIUCUUFUUNUAUGNUOUXFUU
    ENUXFUGUUMUAILZUBUUEUUMUAUGUHUXGUUDUANUGUUCURULUMUQUMULUMZUMULUMUNUIUUJUAUUHSIZLZUGIUCYMUUHSUAUG
    UOUXJYKUGUXJUAUUGSIZLZUBYKUUGSUAUHUXLYJUXLUAUUFSIZLZUBYJUUFSUAUHUXNYIUXNUAUUESIZLZNIUCYIUUESUANU
    OUXPYHNUXPUAUUDSIZLZUBYHUUDSUAUHUXRYGSUGUANDUPULUMUQUMULUMULUMUQUMUMULUMUMUIYOUGYMUAILZUBYDYMUAU
    GUHUXSYCUXSUGNWNLZUBZNIUCZUBZUBZSIUCZUAILZYCYMUYEUAUGYKUYDUGSSYLLSYJUGILZUBUYDYJUGSUHUYGUYCUYGSY
    IUGILZUBUYCYIUGSUHUYHUYBUYHSYHUGILZNIUCUYBYHUGSNUOUYIUYANUYISYGUGILZUBUYAYGUGSUHUYJUXTUGNSWMURUL
    UMUQUMULUMULUMUNUIUYFUGUYDUAILZSIUCYCUYDUAUGSUOUYKYASUYKUGUYCUAILZUBYAUYCUAUGUHUYLXTUYLUGUYBUAIL
    ZUBXTUYBUAUGUHUYMXSUYMUGUYAUAILZNIUCXSUYAUAUGNUOUYNXRNUYNUGUXTUAILZUBXRUXTUAUGUHUYOXQUASUGNDUPUL
    UMUQUMULUMZULUMUQUMUMULUMUMULUMUNYEXNUGYDXMYCXLYCUEXPLZUBZUEIZUCZUBZUBZSIUCZXLYAVUBSXTVUAXSUYTUY
    TXSUYRXRUENNUYSLNUYQUEILZUBXRUYQUENUHVUDXQUENXPUKULUMUNUSULULUQXLVUCXJVUBUFSSXKLSXIUFILZUBVUBXIU
    FSUHVUEVUAVUESXHUFILZUBVUAXHUFSUHVUFUYTVUFSXGUFILZUEIUCUYTXGUFSUEUOVUGUYRUEVUGSXFUFILZUBUYRXFUFS
    UHVUHUYQUFUESXEURULUMUQUMULUMULUMUNUSUMULULUQUMXCXOXAXNNUGUGXBLUGWTNILZUBXNWTNUGUHVUIXMVUIUGUEUF
    VOGLZUBZUEIUCZUBZUBZUFIUCZUBZNILZXMWTVUPNUGWTNUGNWPGLZUGIZHZNIZHZUAILZVUPWQVVBUANNUGWPTUIVVCNUFV
    VALZUBZUFIUCZUBZUAILZVUPVVBVVGUANUFVVAUDUIVVHNVVFUAILZUBVUPVVFUANUHVVIVUOVVINVVEUAILZUFIUCVUOVVE
    UANUFUOVVJVUNUFVVJNVVDUAILZUBVUNVVDUANUHVVKVUMVVKNUEUFWMGLZUBZUEIUCZUBZUAILZVUMVVDVVOUANVVDUFUFV
    USLZUBZUFIZUCZUBZNILZVVOVUTVWANUFUFVUSUDUIVWBUFVVTNILZUBVVOVVTNUFUHVWCVVNVWCUFUENWMGZLZUBZUEIUCZ
    NILZVVNVVTVWGNUFVVRVWFUFUEUEVVSLUEVVQUFILZUBVWFVVQUFUEUHVWIVWEVWIUEUFVWDLZUFILVWEVVQVWJUFUEVVQUF
    UGNWOSILZRILZUGILZVWJVURVWLUGUFWOSRNUGUJUIVWMUFUGVWDLZUGILVWJVWLVWNUGUFVWLUGRVWDLZRILVWNVWKVWORU
    GSRNWMURUIRUGVWDUKUMUIUGUFVWDUKUMUMUIUFUEVWDUKUMULUMUNUIVWHUFVWFNILZUEIUCVVNVWFNUFUEUOVWPVVMUEVW
    PUFVWENILZUBVVMVWENUFUHVWQVVLNUEUFWMURULUMUQUMUMULUMUMUIVVPNVVNUAILZUBVUMVVNUANUHVWRVULVWRNVVMUA
    ILZUEIUCVULVVMUANUEUOVWSVUKUEVWSNVVLUAILZUBVUKVVLUANUHVWTVUJUAUFNUEDUPULUMUQUMULUMUMULUMUQUMULUM
    UMUMUIVUQUGVUONILZUBXMVUONUGUHVXAXLVXAUGVUNNILZUFIUCXLVUNNUGUFUOVXBXJUFVXBUGVUMNILZUBXJVUMNUGUHV
    XCXIVXCUGVULNILZUBXIVULNUGUHVXDXHVXDUGVUKNILZUEIUCXHVUKNUGUEUOVXEXGUEVXEUGVUJNILZUBXGVUJNUGUHVXF
    XFNUFUGUEDUPULUMUQUMULUMULUMUQUMULUMUMULUMUNUSUMULWSXDNWRUDUSUMVFWSUASRDUTUSUMUMUMWBRSWAGLZRIZHZ
    SIZHZVKSRWATVXKUAVXJLZUBZUAIZUCZUBZVKUAVXJUDVXPSUAVJGLZSIZHZUAIZHZVKVXPRVXTLZUBZRIZUCZUBZVYAVXOV
    YEVXOSUGVOGLZUBZSIUCZUBZUBZNIZUCZUBZUBZUGIUCZVYEVXOUXIUCZUBZUBZUGIUCVYPVXMVYSUAUGUGVXNLUGVXLUAIL
    ZUBVYSVXLUAUGUHVYTVYRVYTUGNUAXEGLZUBZNIUCZUBZUBZUGIZUCZUBZUAILZVYRVXLWUHUAUGVXLUAUAVXHLZUBZUAIZU
    CZUBZSILZWUHVXIWUNSUAUAVXHUDUIWUOUAWUMSILZUBWUHWUMSUAUHWUPWUGWUPUAYAUGIUCZSILZWUGWUMWUQSUAWUKYAU
    AUGUGWULLUGWUJUAILZUBYAWUJUAUGUHWUSXTWUSUYLXTWUJUYCUAUGWUJUARSVTBILZAILZRILZUYCVXGWVARUAVTBASRUJ
    UIWVBUANSRDFZGLZUBZNIUCZUBZRILZUYCWVAWVGRUAWVARNSVGGLZUBZNIUCZUBZAILZWVGWUTWVLARWUTSBAUUSLZOILZB
    ILZWVLVTWVOBSVQNOABUJUIWVPSSVHLZUBZSIZUCZUBZBILZWVLWVOWWABSWVOBSOVGGZLZUBZSIUCZUBZOILZWWAWVNWWGO
    BWVNAUWALZWWGVQUVTNAUWCUIWWIAUWDLZUBWWGUVSNAUHWWJWWFWWJAUVQNIZLZSIUCWWFUVQNASUOWWLWWESWWLAUVPNIZ
    LZUBWWEUVPNAUHWWNWWDNOASDUPULUMUQUMULUMUMUIWWHBWWFOILZUBWWAWWFOBUHWWOWVTWWOBWWEOILZSIUCWVTWWEOBS
    UOWWPWVRSWWPBWWDOILZUBWVRWWDOBUHWWQWVQOSBVGURULUMUQUMULUMUMUIWWBSWVTBIZLZUBWVLWVTBSUHWWSWVKWWSSN
    VHLZUBZNIZUCZBIZLZWVKWVTWXCBSWVRWXASNNWVSLNWVQSILZUBWXAWVQSNUHWXFWWTSNVHUKULUMUNUIWXESWXABIZLZNI
    UCWVKWXABSNUOWXHWVJNWXHSWWTBIZLZUBWVJWWTBSUHWXJWVIBNSVGURULUMUQUMUMULUMUMUMUIWVMRWVKAILZUBWVGWVK
    ARUHWXKWVFWXKRWVJAILZNIUCWVFWVJARNUOWXLWVENWXLRWVIAILZUBWVEWVIARUHWXMWVDASRNDUPULUMUQUMULUMUMUIW
    VHUAWVFRILZUBUYCWVFRUAUHWXNUYBWXNUAWVERILZNIUCUYBWVERUANUOWXOUYANWXOUAWVDRILZUBUYAWVDRUAUHWXPUXT
    RSUANDUPULUMUQUMULUMUMUMUIUYPUMULUMUNUIWURUAYBLZUGIUCWUGYASUAUGUOWXQWUEUGWXQUAXTSILZUBWUEXTSUAUH
    WXRWUDWXRUAXSSILZUBWUDXSSUAUHWXSWUCWXSUAXRSILZNIUCWUCXRSUANUOWXTWUBNWXTUAXQSILZUBWUBXQSUAUHWYAWU
    ASNUAXEURULUMUQUMULUMULUMUQUMUMULUMUMUIWUIUGWUGUAILZUBVYRWUGUAUGUHWYBVYQWYBUGUUQUBZSIUCZUAILZVYQ
    WUGWYDUAUGWUEWYCUGSSWUFLSWUDUGILZUBWYCWUDUGSUHWYFUUQWYFSWUCUGILZUBUUQWUCUGSUHWYGUUPWYGSWUBUGILZN
    IUCUUPWUBUGSNUOWYHUUNNWYHSWUAUGILZUBUUNWUAUGSUHWYIUUMUGUASNDUPULUMUQUMULUMULUMUNUIWYEUGWYCUAILZS
    IUCVYQWYCUAUGSUOWYJUUHSWYJUURUBUUHUUQUAUGUHUURUUGUXHULUMUQUMUMULUMUMULUMUNVYSVYOUGVYRVYNVYQVYMVY
    QSUGWVCGZLZUBZSIZUCZUBZUBZRIUCZVYMVYQNWYKLZUBZNIUCZUBZUBZRIUCWYRUUHXUCSRRUXILRUXKLZUBXUCUUGSRUHX
    UDXUBXUDRUXMLZUBXUBUUFSRUHXUEXUAXUERUXOLZNIUCXUAUUESRNUOXUFWYTNXUFRUXQLZUBWYTUUDSRUHXUGWYSSUGRND
    UPULUMUQUMULUMULUMUNXUCWYQRXUBWYPXUAWYOWYOXUAWYMWYTSNNWYNLNWYLSILZUBWYTWYLSNUHXUHWYSSNWYKUKULUMU
    NUSULULUQUMVYMWYRVYKWYQNRRVYLLRVYJNILZUBWYQVYJNRUHXUIWYPXUIRVYINILZUBWYPVYINRUHXUJWYOXUJRVYHNILZ
    SIUCWYOVYHNRSUOXUKWYMSXUKRVYGNILZUBWYMVYGNRUHXULWYLNUGRSDUPULUMUQUMULUMULUMUNUSUMULULUQUMVYEVYPV
    YCVYORUGUGVYDLUGVYBRILZUBVYOVYBRUGUHXUMVYNXUMUGSRVOGZLZUBZSIZUCZUBZUBZNIUCZUBZRILZVYNVYBXVBRUGVY
    BRNVXRLZUBZNIUCZUBZUAILZXVBVXSXVGUARNVXRUDUIXVHRXVFUAILZUBXVBXVFUARUHXVIXVAXVIRXVEUAILZNIUCXVAXV
    EUARNUOXVJXUTNXVJRXVDUAILZUBXUTXVDUARUHXVKXUSXVKRRUAVOGZLZUBZRIZUCZUBZUAILZXUSXVDXVQUARXVDNSUAVI
    BIZLZAILZSILZXVQVXQXWASNVIBAUASUJUIXWBNUUQSILZXVQXWAUUQSNXWASNUAVGGLZUBZNIUCZUBZAILZUUQXVTXWGASX
    VTUAWXCUBZBIZLZXWGVIXWIBUANVHUDZUIXWKUAWXDLZUBXWGWXCBUAUHXWMXWFXWMUAWXGLZNIUCXWFWXABUANUOXWNXWEN
    XWNUAWXILZUBXWEWWTBUAUHXWOXWDBNUAVGURULUMUQUMULUMUMUIXWHSXWFAILZUBUUQXWFASUHXWPUUPXWPSXWEAILZNIU
    CUUPXWEASNUOXWQUUNNXWQSXWDAILZUBUUNXWDASUHXWRUUMAUASNDUPULUMUQUMULUMUMUIXWCNUUPSILZUBXVQUUPSNUHX
    WSXVPXWSNRUULLZUBZRIUCZSILZXVPUUPXXBSNUUNXXANRRUUOLRUUMNILZUBXXAUUMNRUHXXDXWTNRUULUKULUMUNUIXXCN
    XXASIZLZRIUCXVPXXASNRUOXXFXVNRXXFNXWTSILZUBXVNXWTSNUHXXGXVMSUANRDUPULUMUQUMUMULUMUMUMUIXVRRXVPUA
    ILZUBXUSXVPUARUHXXHXURXXHRSXVLLZUBZSIUCZUAILZXURXVPXXKUARXVNXXJRSSXVOLSXVMRILZUBXXJXVMRSUHXXMXXI
    RSXVLUKULUMUNUIXXLRXXJUAILZSIUCXURXXJUARSUOXXNXUPSXXNRXXIUAILZUBXUPXXIUARUHXXOXUOUASRVOURULUMUQU
    MUMULUMUMULUMUQUMULUMUMUIXVCUGXVARILZUBVYNXVARUGUHXXPVYMXXPUGXUTRILZNIUCVYMXUTRUGNUOXXQVYKNXXQUG
    XUSRILZUBVYKXUSRUGUHXXRVYJXXRUGXURRILZUBVYJXURRUGUHXXSVYIXXSUGXUPRILZSIUCVYIXUPRUGSUOXXTVYHSXXTU
    GXUORILZUBVYHXUORUGUHXYAVYGRSUGVOURULUMUQUMULUMULUMUQUMULUMUMULUMUNUSUMULVYAVYFRVXTUDUSUMVKVYAUA
    SVJTUSUMUMUMVAVBABDFGZHZBIZHZAIZHZBBACDFGZLZCIJZKZAIZHZPVKVNPOXYFXYLNCVPLZCIJZKZBBAXYOGLZAIJZKZP
    OXYFLZOXYLLZPABXYOQXYPXYTXYSYUAXYPUVTUBZNIZUCZUBZXYTXYPRSXYOGLZRIZHZSIZHZYUESRXYOTYUJUAYUILZUBZU
    AIUCZUBYUEUAYUIUDYUMYUDYUMSOWMGZLZUBZSIZUCZUBZUBZUAIUCZYUDYULYUTUAYUKYUSYUKUGYUNLZUBZUGIUCZUBZYU
    SYUKUAUAYUGLZUBZUAIZUCZUBZSILZYVEYUHYVJSUAUAYUGUDUIYVKUAYVISILZUBYVEYVISUAUHYVLYVDYVLUAUGUVILZUB
    ZUGIUCZSILZYVDYVIYVOSUAYVGYVNUAUGUGYVHLUGYVFUAILZUBYVNYVFUAUGUHYVQYVMYVQUGUAUVILZUAILYVMYVFYVRUA
    UGYVFUARSXYNNIZLZCILZRILZYVRYUFYWARUAXYNNCSRUJUIYWBUAUWRLYVRYWAUVJRUAYWARCUVILZCILUVJYVTYWCCRNOS
    CDUPUICRUVIUKUMUIRUAUVIUKUMUMUIUAUGUVIUKUMULUMUNUIYVPUAYVNSILZUGIUCYVDYVNSUAUGUOYWDYVCUGYWDUAYVM
    SILZUBYVCYVMSUAUHYWEYVBSOUAUGDUPULUMUQUMUMULUMUMYVDYURYURYVDYUPYVCSUGUGYUQLUGYUOSILZUBYVCYUOSUGU
    HYWFYVBSUGYUNUKULUMUNUSULUMULUQYUDYVAYUBYUTNUAUAYUCLUAUWALZUBYUTUVTNUAUHYWGYUSYWGUAUWDLZUBYUSUVS
    NUAUHYWHYURYWHUAWWKLZSIUCYURUVQNUASUOYWIYUPSYWIUAWWMLZUBYUPUVPNUAUHYWJYUONOUASDUPULUMUQUMULUMULU
    MUNUSUMULUMUMXYTYUEXYTONXYDLZUBZNIZUCZUBZAIZLZYUEXYEYWOAONXYDUDZUIYWQOYWNAIZLZUBYUEYWNAOUHYWTYUD
    YWTOYWLAILZNIUCYUDYWLAONUOYXAYUBNYXAOYWKAILZUBYUBYWKAOUHYXBUVTYXBOSAVOGZLZUBZSIZUCZUBZAILZUVTYWK
    YXHAOYWKNNXYBLZUBZNIZUCZUBZBILZYXHXYCYXNBNNXYBUDUIYXONYXMBILZUBYXHYXMBNUHYXPYXGYXPNSXYBLZUBZSIUC
    ZBILZYXGYXMYXSBNYXKYXRNSSYXLLSYXJNILZUBYXRYXJNSUHYYAYXQNSXYBUKULUMUNUIYXTNYXRBILZSIUCYXGYXRBNSUO
    YYBYXESYYBNYXQBILZUBYXEYXQBNUHYYCYXDBANSDUPULUMUQUMUMULUMUMZUIYXIOYXGAILZUBUVTYXGAOUHYYEUVSYYEOY
    XEAILZSIUCUVSYXEAOSUOYYFUVQSYYFOYXDAILZUBUVQYXDAOUHYYGUVPASOVOURULUMUQUMULUMUMULUMUQUMULUMUMUSUM
    XYSRYUNLZUBZUAIUCZUBZUBZRIZUCZUBZYUAXYSUARXYRGLZUAIZHZRIZHZYYORUAXYRTYYTSYYSLZUBZSIUCZUBYYOSYYSU
    DUUUCYYNUUUCYUPUAIZUCZUBZUBZSIUCZYYNUUUBUUUGSUUUAUUUFUUUASOXEGZLZUBZUGIUCZUBZUUUFUUUASSYYQLZUBZS
    IZUCZUBZRILZUUUMYYRUUURRSSYYQUDUIUUUSSUUUQRILZUBUUUMUUUQRSUHUUUTUUULUUUTSRUUUILZUBZUGIUCZRILZUUU
    LUUUQUUVCRSUUUOUUVBSUGUGUUUPLUGUUUNSILZUBUUVBUUUNSUGUHUUVEUUVAUUVEUGUVJSILUUVAUUUNUVJSUGUUUNSUAR
    XYQBILZAILZUAILZUVJYYPUUVGUASXYQBARUAUJUIUUVHSYYHUAILUVJUUVGYYHUASUUVGUARWWCLZAILYYHUUVFUUVIAUAU
    UVFRBAYVSLZCILZBILZUUVIXYQUUVKBRXYNNCABUJUIUUVLRBWWCLZBILUUVIUUVKUUVMBRUUVKBCWWCLZCILUUVMUUVJUUV
    NCBNOACDUPUICBWWCUKUMUIBRWWCUKUMUMUIAOUARDUPUMUIUAOSRDUPUMUMUISOUGRDUPUMULUMUNUIUUVDSUUVBRILZUGI
    UCUUULUUVBRSUGUOUUVOUUUKUGUUVOSUUVARILZUBUUUKUUVARSUHUUVPUUUJRSUUUIUKULUMUQUMUMULUMUMUUULUUUEUUU
    EUUULYUPUUUKUAUGUGUUUDLUGYUOUAILZUBUUUKYUOUAUGUHUUVQUUUJUAOUGSDUPULUMUNUSULUMULUQYYNUUUHYYLUUUGR
    SSYYMLSYYKRILZUBUUUGYYKRSUHUUVRUUUFUUVRSYYJRILZUBUUUFYYJRSUHUUVSUUUEUUVSSYYIRILZUAIUCUUUEYYIRSUA
    UOUUVTYUPUAUUVTSYYHRILZUBYUPYYHRSUHUUWAYUORSYUNUKULUMUQUMULUMULUMUNUSUMULUMUMYUAYYOYUAOSNXYJGLZS
    IZHZNIZHZAIZLZYYOXYKUUWFAONSXYJTZUIUUWHORUUWELZUBZRIUCZUBZAIZLZYYOUUWFUUWMAORUUWEUDZUIUUWOOUUWLA
    IZLZUBYYOUUWLAOUHUUWRYYNUUWROUUWKAIZLZRIUCYYNUUWKAORUOUUWTYYLRUUWTOUUWJAIZLZUBYYLUUWJAOUHUUXBYYK
    UUXBORAWMGZLZUBZUAIUCZUBZAIZLZYYKUUWJUUXGAOUUWJRRUUWCLZUBZRIZUCZUBZNILZUUXGUUWDUUXNNRRUUWCUDUIUU
    XORUUXMNILZUBUUXGUUXMNRUHUUXPUUXFUUXPRNUUXCLZUBZUAIUCZNILZUUXFUUXMUUXSNRUUXKUUXRRUAUAUUXLLUAUUXJ
    RILZUBUUXRUUXJRUAUHUUYAUUXQUUYAUANAWVCGLZRILUUXQUUXJUUYBRUAUUXJRSNXYIBILZCILZSILZUUYBUUWBUUYDSRX
    YIBCNSUJUIUUYERNAUUCGZLZSILUUYBUUYDUUYGSRUUYDSNXYHLZCILUUYGUUYCUUYHCSBNXYHUKUICASNDUPUMUISARNDUP
    UMUMUIRAUANDUPUMULUMUNUIUUXTRUUXRNILZUAIUCUUXFUUXRNRUAUOUUYIUUXEUAUUYIRUUXQNILZUBUUXEUUXQNRUHUUY
    JUUXDNRUUXCUKULUMUQUMUMULUMUMZUIUUXIOUUXFAIZLZUBYYKUUXFAOUHUUYMYYJUUYMOUUXEAIZLZUAIUCYYJUUXEAOUA
    UOUUYOYYIUAUUYOOUUXDAIZLZUBYYIUUXDAOUHUUYQYYHAROWMURULUMUQUMULUMUMULUMUQUMULUMUMUMUSUMVAVBVCXYGV
    KXYMVNXYGNXYFLZUBZNIZUCZUBZVKNXYFUDUVUBSNVJGLZSIZHZNIZHZVKUVUBRUVUFLZUBZRIUCZUBZUVUGUVUAUVUJUVUA
    UAUVCLZUBZUAIUCZUBZUBZSIZUCZUBZUBZRIUCUVUJUUYSUVUTNRRUUYTLRUUYRNILZUBUVUTUUYRNRUHUVVAUVUSUVVARRN
    UUCGZLZUBZRIZUCZUBZUBZSIUCZUBZNILZUVUSUUYRUVVJNRUUYRNYWPLZUVVJXYEYWOANYWRUIUVVLNYWSLZUBUVVJYWNAN
    UHUVVMUVVIUVVMNRUUYFLZUBZRIUCZUBZUBZSIUCZAILZUVVIYWNUVVSANYWLUVVRNSSYWMLSYWKNILZUBUVVRYWKNSUHUVW
    AUVVQUVWASYXHNILZUVVQYWKYXHNSYYDUIUVWBSYXGNILZUBUVVQYXGNSUHUVWCUVVPUVWCSRYXCLZUBZRIUCZNILZUVVPYX
    GUVWFNSYXEUVWESRRYXFLRYXDSILZUBUVWEYXDSRUHUVWHUVWDSRYXCUKULUMUNUIUVWGSUVWENILZRIUCUVVPUVWENSRUOU
    VWIUVVORUVWISUVWDNILZUBUVVOUVWDNSUHUVWJUVVNNASRDUPULUMUQUMUMULUMUMULUMUNUIUVVTNUVVRAILZSIUCUVVIU
    VVRANSUOUVWKUVVHSUVWKNUVVQAILZUBUVVHUVVQANUHUVWLUVVGUVWLNUVVPAILZUBUVVGUVVPANUHUVWMUVVFUVWMNUVVO
    AILZRIUCUVVFUVVOANRUOUVWNUVVDRUVWNNUVVNAILZUBUVVDUVVNANUHUVWOUVVCARNUUCURULUMUQUMULUMULUMUQUMUMU
    LUMUMUIUVVKRUVVINILZUBUVUSUVVINRUHUVWPUVURUVWPRUVVHNILZSIUCUVURUVVHNRSUOUVWQUVUPSUVWQRUVVGNILZUB
    UVUPUVVGNRUHUVWRUVUOUVWRRUVVFNILZUBUVUOUVVFNRUHUVWSUVUNUVWSRUAUVVBLZUBZUAIUCZNILZUVUNUVVFUVXBNRU
    VVDUVXARUAUAUVVELUAUVVCRILZUBUVXAUVVCRUAUHUVXDUVWTRUAUVVBUKULUMUNZUIUVXCRUVXANILZUAIUCUVUNUVXANR
    UAUOUVXFUVUMUAUVXFRUVWTNILZUBUVUMUVWTNRUHUVXGUVULNUARUUCURULUMUQUMUMULUMULUMUQUMULUMUMULUMUNUVUT
    UVUIRUVUSUVUHUVUSSRWMGLZUBZSIUCZUBZUBZUAIZUCZUBZUVUHUVURUVXNUVURXVAUVXNUVURUAXUNLZUBZUAIUCZUBZUB
    ZNIUCXVAUVUPUVXTSNNUVUQLNUVUOSILZUBUVXTUVUOSNUHUVYAUVXSUVYANUVUNSILZUBUVXSUVUNSNUHUVYBUVXRUVYBNU
    VUMSILZUAIUCUVXRUVUMSNUAUOUVYCUVXQUAUVYCNUVULSILZUBUVXQUVULSNUHUVYDUVXPSRNUADUPULUMUQUMULUMULUMU
    NUVXTXUTNUVXSXUSUVXRXURXURUVXRXUPUVXQSUAUAXUQLUAXUOSILZUBUVXQXUOSUAUHUVYEUVXPSUAXUNUKULUMUNUSULU
    LUQUMUVXNXVAUVXLXUTUANNUVXMLNUVXKUAILZUBXUTUVXKUANUHUVYFXUSUVYFNUVXJUAILZUBXUSUVXJUANUHUVYGXURUV
    YGNUVXIUAILZSIUCXURUVXIUANSUOUVYHXUPSUVYHNUVXHUAILZUBXUPUVXHUANUHUVYIXUOUARNSDUPULUMUQUMULUMULUM
    UNUSUMULUVUHUVXOUVUHRRUVUDLZUBZRIZUCZUBZNILZUVXOUVUEUVYNNRRUVUDUDUIUVYORUVYMNILZUBUVXOUVYMNRUHUV
    YPUVXNUVYPRSVWDLZUBZSIUCZUBZUBZUAIUCZNILZUVXNUVYMUWUBNRUVYKUWUARUAUAUVYLLUAUVYJRILZUBUWUAUVYJRUA
    UHUWUDUVYTUWUDUAUANWVCGZLZUBZUAIZUCZUBZRILZUVYTUVYJUWUJRUAUVYJRSNXVSLZAILZSILZUWUJUVUCUWUMSRVIBA
    NSUJUIUWUNRUVVGSILZUWUJUWUMUVVGSRUWUMSSNVGGZLZUBZSIZUCZUBZAILZUVVGUWULUWVAASUWULNXWJLZUWVAVIXWIB
    NXWLUIUWVCNWXDLZUBUWVAWXCBNUHUWVDUWUTUWVDNWWRLZUWUTWXCWVTBNWXAWVRNSSWXBLSWWTNILZUBWVRWWTNSUHUWVF
    WVQNSVHUKULUMUNUIUWVENWVRBILZSIUCUWUTWVRBNSUOUWVGUWURSUWVGNWVQBILZUBUWURWVQBNUHUWVHUWUQBSNVGURUL
    UMUQUMUMULUMUMUIUWVBSUWUTAILZUBUVVGUWUTASUHUWVIUVVFUWVISRUWUPLZUBZRIUCZAILZUVVFUWUTUWVLASUWURUWV
    KSRRUWUSLRUWUQSILZUBUWVKUWUQSRUHUWVNUWVJSRUWUPUKULUMUNUIUWVMSUWVKAILZRIUCUVVFUWVKASRUOUWVOUVVDRU
    WVOSUWVJAILZUBUVVDUWVJASUHUWVPUVVCANSRDUPULUMUQUMUMULUMUMUIUWUORUVVFSILZUBUWUJUVVFSRUHUWVQUWUIUW
    VQRUVXBSILZUWUIUVVFUVXBSRUVXEUIUWVRRUVXASILZUAIUCUWUIUVXASRUAUOUWVSUWUGUAUWVSRUVWTSILZUBUWUGUVWT
    SRUHUWVTUWUFSNRUADUPULUMUQUMUMULUMUMUMUIUWUKUAUWUIRILZUBUVYTUWUIRUAUHUWWAUVYSUWWAUASUWUELZUBZSIU
    CZRILZUVYSUWUIUWWDRUAUWUGUWWCUASSUWUHLSUWUFUAILZUBUWWCUWUFUASUHUWWFUWWBUASUWUEUKULUMUNUIUWWEUAUW
    WCRILZSIUCUVYSUWWCRUASUOUWWGUVYRSUWWGUAUWWBRILZUBUVYRUWWBRUAUHUWWHUVYQRNUASDUPULUMUQUMUMULUMUMUL
    UMUNUIUWUCRUWUANILZUAIUCUVXNUWUANRUAUOUWWIUVXLUAUWWIRUVYTNILZUBUVXLUVYTNRUHUWWJUVXKUWWJRUVYSNILZ
    UBUVXKUVYSNRUHUWWKUVXJUWWKRUVYRNILZSIUCUVXJUVYRNRSUOUWWLUVXISUWWLRUVYQNILZUBUVXIUVYQNRUHUWWMUVXH
    NSRWMURULUMUQUMULUMULUMUQUMUMULUMUMUSUMULUQUMULUVUGUVUKRUVUFUDUSUMVKUVUGNSVJTUSUMUMXYMNXYLLZUBZN
    IZUCZUBZVNNXYLUDUWWRSRSNVMFGLZRIJZKZNIZHZVNUWWRUAUWXBLZUBZUAIUCZUBZUWXCUWWQUWXFUWWQXXEUCZUBZUBZR
    IUCZUBZUBZUAIUCUWXFUWWOUWXMNUAUAUWWPLUAUWWNNILZUBUWXMUWWNNUAUHUWXNUWXLUWXNUAVWOUBZUAIZUCZUBZUBZR
    IUCZUBZNILZUWXLUWWNUWYANUAUWWNNUUWGLZUWYAXYKUUWFANUUWIUIUWYCNUUWNLZUWYAUUWFUUWMANUUWPUIUWYDNUUWQ
    LZUBUWYAUUWLANUHUWYEUWXTUWYENUUWSLZRIUCUWXTUUWKANRUOUWYFUWXSRUWYFNUUXALZUBUWXSUUWJANUHUWYGUWXRUW
    YGNUUXHLZUWXRUUWJUUXGANUUYKUIUWYHNUUYLLZUBUWXRUUXFANUHUWYIUWXQUWYINUUYNLZUAIUCUWXQUUXEANUAUOUWYJ
    UWXOUAUWYJNUUYPLZUBUWXOUUXDANUHUWYKVWOARNWMURULUMUQUMULUMUMULUMUQUMULUMUMUMUIUWYBUAUWXTNILZUBUWX
    LUWXTNUAUHUWYLUWXKUWYLUAUWXSNILZRIUCUWXKUWXSNUARUOUWYMUWXJRUWYMUAUWXRNILZUBUWXJUWXRNUAUHUWYNUWXI
    UWYNUAUWXQNILZUBUWXIUWXQNUAUHUWYOUWXHUWYOUAUVVDSIUCZNILZUWXHUWXQUWYPNUAUWXOUVVDUASSUWXPLSVWOUAIL
    ZUBUVVDVWOUASUHUWYRUVVCUANSRDUPULUMUNUIUWYQUAUVVDNILZSIUCUWXHUVVDNUASUOUWYSXXASUWYSUAUVVCNILZUBX
    XAUVVCNUAUHUWYTXWTNRUAUUCURULUMUQUMUMULUMULUMUQUMULUMUMULUMUNUWXMUWXEUAUWXLUWXDUWXLUFUAUEDFZGZLZ
    UBZUEIUCZUBZUBZUFIZUCZUBZUWXDUWXKUXUIUWXKRUXUBLZUBZUEIZUCZUBZUBZRIUCZUXUIUWXJUXUPRUWXIUXUOUWXHUX
    UNUXUNUWXHUXULXXAUESSUXUMLSUXUKUEILZUBXXAUXUKUESUHUXURXWTUEUASRDUPULUMUNUSULULUQUXUIUXUQUXUGUXUP
    UFRRUXUHLRUXUFUFILZUBUXUPUXUFUFRUHUXUSUXUOUXUSRUXUEUFILZUBUXUOUXUEUFRUHUXUTUXUNUXUTRUXUDUFILZUEI
    UCUXUNUXUDUFRUEUOUXVAUXULUEUXVARUXUCUFILZUBUXULUXUCUFRUHUXVBUXUKUFRUXUBUKULUMUQUMULUMULUMUNUSUMU
    LUWXDUXUJUWXDUAUGUAUWWTGLZUGIZHZUAIZHZNILZUXUJUWXAUXVGNUAUAUGUWWTTUIUXVHUAUFUXVFLZUBZUFIUCZUBZNI
    LZUXUJUXVGUXVLNUAUFUXVFUDUIUXVMUAUXVKNILZUBUXUJUXVKNUAUHUXVNUXUIUXVNUAUXVJNILZUFIUCUXUIUXVJNUAUF
    UOUXVOUXUGUFUXVOUAUXVINILZUBUXUGUXVINUAUHUXVPUXUFUXVPUAUFNUXUAGZLZUBZUEIUCZUBZNILZUXUFUXVIUXWANU
    AUXVIUFUFUXVDLZUBZUFIZUCZUBZUAILZUXWAUXVEUXWGUAUFUFUXVDUDUIUXWHUFUXWFUAILZUBUXWAUXWFUAUFUHUXWIUX
    VTUXWIUFUAUXVQLZUBZUEIUCZUAILZUXVTUXWFUXWLUAUFUXWDUXWKUFUEUEUXWELUEUXWCUFILZUBUXWKUXWCUFUEUHUXWN
    UXWJUXWNUEUANUFDFGLZUFILUXWJUXWCUXWOUFUEUXWCUFUGUAUWWSSILZRILZUGILZUXWOUXVCUXWQUGUFUWWSSRUAUGUJU
    IUXWRUFUANXEGLZUGILUXWOUXWQUXWSUGUFUXWQUGUWUFRILUXWSUXWPUWUFRUGUXWPUARSCNVLBILZAIJGLZSILZUWUFUWW
    SUXXASUAVLBCARNSVDUIUXXBUARSUXWTCILZAILZSILZUWUFUXXAUXXDSUAUXWTCASRUJUIUXXEUAUWWBSILUWUFUXXDUWWB
    SUAUXXDRUWUQAILUWWBUXXCUWUQARUXXCSCUWUPLZCILUWUQUXWTUXXFCSBCNVGURUICSUWUPUKUMUIANRSDUPUMUISUAUWU
    EUKUMUMUMUIRNUGUADUPUMUIUGNUFUADUPUMUMUIUFNUEUADUPUMULUMUNUIUXWMUFUXWKUAILZUEIUCUXVTUXWKUAUFUEUO
    UXXGUXVSUEUXXGUFUXWJUAILZUBUXVSUXWJUAUFUHUXXHUXVRUAUFUXVQUKULUMUQUMUMULUMUMUIUXWBUAUXVTNILZUBUXU
    FUXVTNUAUHUXXIUXUEUXXIUAUXVSNILZUEIUCUXUEUXVSNUAUEUOUXXJUXUDUEUXXJUAUXVRNILZUBUXUDUXVRNUAUHUXXKU
    XUCNUFUAUXUAURULUMUQUMULUMUMULUMUQUMULUMUMUMUSUMULUQUMULUWXCUWXGUAUWXBUDUSUMVNUWXCNSRVMUTUSUMUMV
    AVBVE $.
$}

$( q11_25: PM *11.25, Vol. I (1910) p. 160; Lean PM.q11_25 at ind, ind. $)
${
  $d ph2 x $.
  $d ph2 y $.
  $d x y $.
  q11_25 $p |- ( -. ( ex2 ph2 ) <-> ( all2 ( \ x . ( \ y . -. ( ( ph2 x ) y ) ) ) ) ) $=
    ( tap2 wap wn tlam tlam2 wall2 wex2 wb q11_22 t4_12 qiffMp ax-mp qiffSymm )
    ABACDEFBGHIZCJZFZRQFKZQSKZABCLTUARQMNOP $.
$}

$( q11_26: PM *11.26, Vol. I (1910) p. 161; Lean PM.q11_26 at ind, ind. $)
${
  $d i ph2 $.
  $d i t $.
  $d i x $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_26 $p |- ( ( ex ( \ x . ( all ( ph2 x ) ) ) ) -> ( all ( \ y . ( ex ( \ x . ( ( ph2 x ) y ) ) ) ) ) ) $=
    ( tap2 wall tlam wex v.v wap wi v.u q10_1 v.t cv-eta0 cv-refl cv-imp bt-imp0 cv-red0
    cv-ball00 cv-bap2a cv-all0 cv-trans cv-sym cv-mp q10_11 wfimp q10_28 df-fimp v.i cv-cbv0
    ax-mp wn df-ex cv-neg cv-bneg0 cv-bap0 q10_11_21 )
    ACDZEZAFZGZHBURIAFZGZBFZVAHURIZAFZGZJZVAHVDIZJUSVEJZAFZEZVHKVKKCDZEZHVMIZJZKVKIZHVMLVPMVMIZMFEZV
    OJZVQVNVSVOVOMVMNVOOPVQVTVQKUTIZKVFIZJVTUSVEAKQWAVSWBVOWAKMURIZMFEZAFIZVSUSWDAKMURNRWEKWCAFIZMFE
    VSWCAKMSWFVRMAMKCTUAUBUBAHKCTPUBUCUBUDUEUTVFUFZVHJVLVHJUTVFUGWGVLVHVHWGMUTIZMVFIZJZMFEZVLMUTVFUH
    WKUIMCDZIZUIFEZHWLIZJZMFEZVLWJWPMWHWNWIWOWHMUIURIZUIFEZAFIZWNUSWSAMUIURNRWTMWRAFIZUIFEWNWRAMUISX
    AWMUIAUIMCTUAUBUBAHMCTZPZUAVLWQVJWPAMMVKIWJWPUSVEAMQXCUBUJUCUBUBVHOPUDUKVAVAVGVIVAOVGWOULZMFEZUL
    ZVIVGWIULZMFEZULXFMVFUMXHXEXGXDMWIWOXBUNUAUNUBVIXFVIHMVBIZULZMFEZULZBFIZXFVCXLBHMVBUMRXMHXKBFIZU
    LXFXKBHUOXNXEXNHXJBFIZMFEXEXJBHMSXOXDMXOHXIBFIZULXDXIBHUOXPWOXPHBWLIZBFIWOXIXQBHABMCTRBHWLUPUBUN
    UBUAUBUNUBUBUCUBPUDUQ $.
$}

$( q11_27: PM *11.27, Vol. I (1910) p. 161; Lean PM.q11_27 at ind, ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i m $.
  $d i ph3 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j m $.
  $d j ph3 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k m $.
  $d k ph3 $.
  $d k t $.
  $d k u $.
  $d k z $.
  $d m ph3 $.
  $d m t $.
  $d m u $.
  $d m z $.
  $d ph3 t $.
  $d ph3 u $.
  $d ph3 v $.
  $d ph3 x $.
  $d ph3 y $.
  $d ph3 z $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_27 $p |- ( ( ( ex2 ( \ x . ( \ y . ( ex ( ( ph3 x ) y ) ) ) ) ) <-> ( ex ( \ x . ( ex2 ( ph3 x ) ) ) ) ) /\ ( ( ex ( \ x . ( ex2 ( ph3 x ) ) ) ) <-> ( ex3 ph3 ) ) ) $=
    ( tap3 tap2 wex tlam tlam2 wex2 wb wex3 t4_2 cv-refl v.t v.u wap df-ex2 v.i wn wall df-ex
    v.j cv-red0 cv-bneg0 cv-bl2 cv-bap0 cv-neg cv-trans cv-cbv0 cv-ball00 cv-bap3a cv-all0
    cv-bap2a cv-sym cv-iff cv-mp v.v q10_11_281 qiffTrans v.z v.m v.k df-ex3 qandI )
    ABACDZEZFZBGZHZIZVEIZAGZFZJVMCKZJZVJVHFZAGZFZVMVJVJJVJVRJVJLVJVJVJVRVJMVJNOVIEPZNGZFZOGZFZVRONVI
    QWCRWBPZSZRGTZSZVRRWBUAWGRVQPZSZRGTZSZVRWFWJWEWIRWDWHWDNUBRCDZEPZSZNGTZSZSZUBGTZSZWHWDRRVTPZSZRG
    ZTZSZOGPZWSWAXDORRVTUAUCXERXCOGPZSWSXCORUDXFWRXFRNUBOCDZEPZSZNGTZSZSZUBGTZOGPZWRXCXMORXAXLRUBUBX
    BPUBWTRGPZSXLWTRUBUDXOXKXOUBUBRXGEZPZSZUBGZTZSZRGZPZXKWTYARUBWTRNOVGAGPZBGPZNGPZYAVSYENRVGABONUE
    UCYFRRNXGEZPZSZRGZTZSZNGPZYAYEYLNRYENNBXGEZPZSZNGZTZSZBGPZYLYDYSBNYDOOVFPZSZOGZTZSZAGPZYSVGUUEAO
    OVFUAZUCUUFOUUDAGPZSYSUUDAOUDUUHYRUUHONVFPZSZNGTZAGPZYRUUDUUKAOUUBUUJONNUUCPNUUAOGPZSUUJUUAONUDU
    UMUUIONVFUFUGUHUIZUCUULOUUJAGPZNGTYRUUJAONUJUUOYPNUUOOUUIAGPZSYPUUIAOUDUUPYOABONCUKUGUHULUHUHUGU
    HUHUCYTNYRBGPZSYLYRBNUDUUQYKUUQNRYNPZSZRGTZBGPZYKYRUUTBNYPUUSNRRYQPRYONGPZSUUSYONRUDUVBUURNRYNUF
    UGUHUIUCUVANUUSBGPZRGTYKUUSBNRUJUVCYIRUVCNUURBGPZSYIUURBNUDUVDYHBRNXGUMUGUHULUHUHUGUHUHUCYMRYKNG
    PZSYAYKNRUDUVEXTUVERUBYGPZSZUBGTZNGPZXTYKUVHNRYIUVGRUBUBYJPUBYHRGPZSUVGYHRUBUDUVJUVFRUBYGUFUGUHU
    IUCUVIRUVGNGPZUBGTXTUVGNRUBUJUVKXRUBUVKRUVFNGPZSXRUVFNRUDUVLXQNUBRXGUMUGUHULUHUHUGUHUHUHUCYCUBXT
    RGZPZSXKXTRUBUDUVNXJUVNUBNXPPZSZNGTZRGPZXJXTUVQRUBXRUVPUBNNXSPNXQUBGZPZSUVPXQUBNUDUVTUVOUBNXPUFU
    GUHUIUCUVRUBUVPRGPZNGTXJUVPRUBNUJUWAXINUWAUBUVORGPZSXIUVORUBUDUWBXHRNUBXGUMUGUHULUHUHUGUHUHUGUHU
    IUCXNRXLOGPZUBGTWRXLORUBUJUWCWQUBUWCRXKOGPZSWQXKORUDUWDWPUWDRXJOGPZSWPXJORUDUWEWOUWERXIOGPZNGTWO
    XIORNUJUWFWNNUWFRXHOGPZSWNXHORUDUWGWMOUBRNCUKUGUHULUHUGUHUGUHULUHUHUGUHUHWSNOWLEPZSZNGTZSZSZOGZT
    ZSZWHWRUWNUWNWRUWLWQOUBUBUWMPUBUWKOGPZSWQUWKOUBUDUWPWPUWPUBUWJOGPZSWPUWJOUBUDUWQWOUWQUBUWIOGPZNG
    TWOUWIOUBNUJUWRWNNUWRUBUWHOGPZSWNUWHOUBUDUWSWMONUBWLUMUGUHULUHUGUHUGUHUIUNUGWHUWOWHROVHPZSZOGTZS
    ZAGZPZUWOVPUXCAROVHUAZUCUXERUXBAGZPZSUWOUXBARUDUXHUWNUXHRUXAAGZPZOGTUWNUXAAROUJUXJUWLOUXJRUWTAGZ
    PZSUWLUWTARUDUXLUWKUXLRNOVEEZPZSZNGTZSZAGZPZUWKUWTUXQARUWTOUUEBGPZUXQVGUUEBOUUGUCUXTOUUDBGPZSUXQ
    UUDBOUDUYAUXPUYAOUUKBGPZUXPUUDUUKBOUUNUCUYBOUUJBGPZNGTUXPUUJBONUJUYCUXONUYCOUUIBGPZSUXOUUIBOUDUY
    DUXNBNOVEUMUGUHULUHUHUGUHUHZUCUXSRUXPAGZPZSUWKUXPARUDUYGUWJUYGRUXOAGZPZNGTUWJUXOARNUJUYIUWINUYIR
    UXNAGZPZSUWIUXNARUDUYKUWHAORNCUKUGUHULUHUGUHUHUGUHULUHUGUHUHUNUHUHUGULUGVRWKRVQUAUNUHUHUHUOUPUQV
    QVLBUQCDZEZFZBGZFZUYPJUQVQPZUQVLPZJUYPLUYPUYQUYPUYRUYPNOUYLEPZSZNGTZSZSZOGTZSZUYQUYPOUYOPZSZOGTZ
    SVUEOUYOUAVUHVUDVUGVUCOVUFVUBVUFOOUYMPZSZOGZTZSZBGZPZVUBUYNVUMBOOUYMUAZUCVUOOVULBGZPZSVUBVULBOUD
    VURVUAVURONUYMPZSZNGTZBGPZVUAVULVVABOVUJVUTONNVUKPNVUIOGPZSVUTVUIONUDVVCVUSONUYMUFUGUHUIUCVVBOVU
    TBGPZNGTVUAVUTBONUJVVDUYTNVVDOVUSBGPZSUYTVUSBOUDVVEUYSBNOUYLUMUGUHULUHUHUGUHUHUGULUGUHUYQVUEUYQU
    QUXDPZVUEVPUXCAUQUXFUCVVFUQUXGPZSVUEUXBAUQUDVVGVUDVVGUQUXIPZOGTVUDUXAAUQOUJVVHVUCOVVHUQUXKPZSVUC
    UWTAUQUDVVIVUBVVIUQUXRPZVUBUWTUXQAUQUYEUCVVJUQUYFPZSVUBUXPAUQUDVVKVUAVVKUQUYHPZNGTVUAUXOAUQNUJVV
    LUYTNVVLUQUYJPZSUYTUXNAUQUDVVMUYSAOUQNCUKUGUHULUHUGUHUHUGUHULUHUGUHUHUNUHUYPUBRUYLEZPZSZUBGZTZSZ
    SZRGTZSZUYRUYPRUYOPZSZRGTZSVWBRUYOUAVWEVWAVWDVVTRVWCVVSVWCOVVNPZSZOGTZSZVVSVWCRVUNPZVWIUYNVUMBRV
    UPUCVWJRVUQPZSVWIVULBRUDVWKVWHVWKRVUJBGPZOGTVWHVUJBROUJVWLVWGOVWLRVUIBGPZSVWGVUIBRUDVWMVWFBORUYL
    UMUGUHULUHUGUHUHVWHVVRVVRVWHVVPVWGUBOOVVQPOVVOUBGPZSVWGVVOUBOUDVWNVWFUBOVVNUFUGUHUIUNUGUHUGULUGU
    HUYRVWBUYRUQUXNNGZFZOGZFZAGZPZVWBVKVWRAUQONVEQZUCVWTUQRVWQPZSZRGTZSZAGZPZVWBVWRVXEAUQRVWQUAZUCVX
    GUQVXDAGZPZSVWBVXDAUQUDVXJVWAVXJUQVXCAGZPZRGTVWAVXCAUQRUJVXLVVTRVXLUQVXBAGZPZSVVTVXBAUQUDVXNVVSV
    XNUQUBRVEEPZSZUBGTZSZAGZPZVVSVXBVXRAUQVXBRRVWOPZSZRGZTZSZOGPZVXRVWPVYEORRVWOUAUCVYFRVYDOGPZSVXRV
    YDORUDVYGVXQVYGRUBUXMPZSZUBGTZOGPZVXQVYDVYJORVYBVYIRUBUBVYCPUBVYARGPZSVYIVYARUBUDVYLVYHVYLUBRUXM
    PZRGPVYHVYAVYMRUBNRUXMUFUCRUBUXMUFUHUGUHUIUCVYKRVYIOGPZUBGTVXQVYIORUBUJVYNVXPUBVYNRVYHOGPZSVXPVY
    HORUDVYOVXOOUBRVEUMUGUHULUHUHUGUHUHZUCVXTUQVXQAGZPZSVVSVXQAUQUDVYRVVRVYRUQVXPAGZPZUBGTVVRVXPAUQU
    BUJVYTVVPUBVYTUQVXOAGZPZSVVPVXOAUQUDWUBVVOARUQUBCUKUGUHULUHUGUHUHUGUHULUHUGUHUHUHUNUHUOUPURUSVMV
    MJVOVMLVMVMVMVNVMMVMOVLPZSZOGZTZSZVNOVLUAWUGNUTYGPZUTGHZIZOGZFZVNWUGRWUKPZSZRGTZSZWULWUFWUOWUFUB
    NWLEZPZSZUBGTZSZSZNGTZSZSZRGTWUOWUDWVEORRWUEPRWUCOGPZSWVEWUCORUDWVFWVDWVFRYASZRGZTZSZOGPZWVDWUCW
    VJORWUCOVWSPZWVJVKVWRAOVXAUCWVLOVXFPZWVJVWRVXEAOVXHUCWVMOVXIPZSWVJVXDAOUDWVNWVIWVNOVXKPZRGTWVIVX
    CAORUJWVOWVGRWVOOVXMPZSWVGVXBAOUDWVPYAWVPOVXSPZYAVXBVXRAOVYPUCWVQOVYQPZSYAVXQAOUDWVRXTWVROVYSPZU
    BGTXTVXPAOUBUJWVSXRUBWVSOWUAPZSXRVXOAOUDWVTXQAROUBCUKUGUHULUHUGUHUHUGUHULUHUGUHUHUHUCWVKRWVIOGPZ
    SWVDWVIORUDWWAWVCWWARUVHSZSZNGTZOGPZWVCWVIWWDORWVGWWCRNNWVHPNYBPZSWWCYARNUDWWFWWBWWFNUVMPZSWWBXT
    RNUDWWGUVHWWGNXRRGPZUBGTUVHXRRNUBUJWWHUVGUBWWHNXQRGPZSUVGXQRNUDWWIUVFRUBNXGUMUGUHULUHUGUHUGUHUIU
    CWWERWWCOGPZNGTWVCWWCORNUJWWJWVBNWWJRWWBOGPZSWVBWWBORUDWWKWVAWWKRUVHOGPZSWVAUVHORUDWWLWUTWWLRUVG
    OGPZUBGTWUTUVGORUBUJWWMWUSUBWWMRUVFOGPZSWUSUVFORUDWWNWURONRUBCUKUGUHULUHUGUHUGUHULUHUHUGUHUHUGUH
    UIWVEWUNRWVDWUMWVDVAVBWLEPZSZVAGTZSZSZVBGZTZSZWUMWVCWXAWVCVAWUQPZSZVAGZTZSZSZNGTZWXAWVBWXHNWVAWX
    GWUTWXFWXFWUTWXDWUSVAUBUBWXEPUBWXCVAGPZSWUSWXCVAUBUDWXJWURVAUBWUQUFUGUHUIUNUGUGULWXAWXIWWSWXHVBN
    NWWTPNWWRVBGPZSWXHWWRVBNUDWXKWXGWXKNWWQVBGPZSWXGWWQVBNUDWXLWXFWXLNWWPVBGPZVAGTWXFWWPVBNVAUJWXMWX
    DVAWXMNWWOVBGPZSWXDWWOVBNUDWXNWXCVBVANWLUMUGUHULUHUGUHUGUHUIUNUHUGWUMWXBWUMRUBRWUIEPZUBGZFZRGZFZ
    OGPZWXBWUJWXSORRUBWUIQUCWXTRVBWXRPZSZVBGTZSZOGPZWXBWXSWYDORVBWXRUAUCWYERWYCOGPZSWXBWYCORUDWYFWXA
    WYFRWYBOGPZVBGTWXAWYBORVBUJWYGWWSVBWYGRWYAOGPZSWWSWYAORUDWYHWWRWYHRVAVBXGEPZSZVAGTZSZOGPZWWRWYAW
    YLORWYAVBVBWXPPZSZVBGZTZSZRGPZWYLWXQWYRRVBVBWXPUAUCWYSVBWYQRGPZSWYLWYQRVBUDWYTWYKWYTVBVAXPPZSZVA
    GTZRGPZWYKWYQXUCRVBWYOXUBVBVAVAWYPPVAWYNVBGPZSXUBWYNVBVAUDXUEXUAXUEVAVBXPPZVBGPXUAWYNXUFVBVAWYNV
    BUBRWUHNGPZUTGPZUBGPZXUFWXOXUHUBVBWUHNUTRUBUEUCXUIVBUVSPXUFXUHXQUBVBXUHUBUTXPPZUTGPXQXUGXUJUTUBN
    UTRXGUMUCUTUBXPUFUHUCUBVBXPUFUHUHUCVBVAXPUFUHUGUHUIUCXUDVBXUBRGPZVAGTWYKXUBRVBVAUJXUKWYJVAXUKVBX
    UARGPZSWYJXUARVBUDXULWYIRVAVBXGUMUGUHULUHUHUGUHUHUCWYMRWYKOGPZSWWRWYKORUDXUMWWQXUMRWYJOGPZVAGTWW
    QWYJORVAUJXUNWWPVAXUNRWYIOGPZSWWPWYIORUDXUOWWOOVBRVACUKUGUHULUHUGUHUHUGUHULUHUGUHUHUHUNUHUGULUHU
    GWULWUPRWUKUAUNUHVNWULONUTCVCUNUHUHUOUPVD $.
$}

$( q11_3: PM *11.3, Vol. I (1910) p. 161; Lean PM.q11_3 at ind, ind. $)
${
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_3 $p |- ( ( p -> ( all2 ph2 ) ) <-> ( all2 ( \ x . ( \ y . ( p -> ( ( ph2 x ) y ) ) ) ) ) ) $=
    ( wall2 wi tap2 wall tlam wap tlam2 v.v wb q10_21 cv-refl v.u cv-eta0 cv-red0 cv-ball00
    cv-bap2a cv-all0 cv-trans cv-sym cv-imp df-all2 cv-iff cv-mp qiffSymm bt-imp0 cv-bvac0
    cv-bap0 cv-cbv0 q10_11_271 v.t cv-bl2 qiffTrans )
    ADEZFZABDGZHZFZBIZHZBACUSJZFZCIZKZEZVCURABLDGZHZLIZJZFZBIHZAVKHZFZMVCURMABVKNVNVCVPURVMVABAAVLUT
    AOZVLPUSJZPIHZUTVLBPVIJZPIHZLIZJZVSVJWALBPVIQZRWCBVTLIJZPIHVSVTLBPSWEVRPLPBDTUAUBUBUTVSPUSQZUCUB
    UDUAAAVOUQVQVOWBHZUQVJWALWDUAUQWGLPDUEUCUBUDUFUGUHVCVFHZBIZHZMVCVHMLVBWIAVJFZACVIJZFZCIZHZMLVBJZ
    LWIJZMWOWKABVIJZFZBIHZWKMWOWKMABVINWTWOWKWKWOWTWMWSCBBWNJBACIZJZBWLCIJZFWSAWLCBUIXBAXCWRACBUJCBV
    IUKUDUBULUCWKOUFUGUHWKWPWOWQWKAWAFZWPAAVJWAVQWDUDWPXDWPLABIZJZLUTBIJZFXDAUTBLUIXFAXGWAABLUJZXGLV
    SBIJZWAUTVSBLWFRXILVRBIJZPIHWAVRBLPSXJVTPBPLDTUAUBUBUDUBUCUBWQWOWQLVEBIZJZCIHWOVEBLCSXLWMCXLXFLV
    DBIZJZFWMAVDBLUIXFAXNWLXHBCLDTUDUBUAUBUCUFUGUMVCVCWJVHVCOWJUNPVGGJZUNIHZPIHZVHWJACPDGZJZFZCIZHZP
    IHXQWHYBBPPWIJPXKJZCIZHYBVEBPCSYCXTCYCPXEJZPXMJZFXTAVDBPUIYEAYFXSABPUJBCPDTUDUBZUAUBULYBXPPYBAUN
    XRJZFZUNIHXPXTYICUNUNYAJZUNXAJZUNXSCIJZFYIAXSCUNUIYKAYLYHACUNUJCUNXRUKUDUBZULYIXOUNYIUNYDJZXOYNY
    IYNYJYIYCXTCUNYGRYMUBUCXOYNVEBCPUNUOUCUBUAUBUAUBVHXQPUNVGUEUCUBUFUGUP $.
$}

$( q11_31: PM *11.31, Vol. I (1910) p. 161; Lean PM.q11_31 at ind, ind. $)
${
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_31 $p |- ( ( ( all2 ph2 ) /\ ( all2 ps2 ) ) <-> ( all2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ps2 x ) y ) ) ) ) ) ) $=
    ( wall2 wa tap2 wall tlam wap tlam2 v.v wb q10_22 v.u cv-eta0 cv-red0 cv-ball00 cv-bap2a
    cv-all0 cv-trans cv-sym cv-and df-all2 cv-iff cv-mp qiffSymm bt-and0 cv-bap0 cv-cbv0
    cv-refl q10_11_271 v.t cv-bl2 qiffTrans )
    CEZDEZFZACGZHZADGZHZFZAIZHZABUSJZBVAJZFZBIZKZEZVEURALCGZHZLIZJZALDGZHZLIZJZFZAIHZVNHZVRHZFZMVEUR
    MAVNVRNWAVEWDURVTVCAVOUTVSVBVOOUSJZOIHZUTVOAOVLJZOIHZLIZJZWFVMWHLAOVLPZQWJAWGLIJZOIHWFWGLAORWLWE
    OLOACSTUAUAUTWFOUSPZUBUAVSOVAJZOIHZVBVSAOVPJZOIHZLIZJZWOVQWQLAOVPPZQWSAWPLIJZOIHWOWPLAORXAWNOLOA
    DSTUAUAVBWOOVAPZUBUAUCTWBUPWCUQWBWIHZUPVMWHLWKTUPXCLOCUDUBUAWCWRHZUQVQWQLWTTUQXDLODUDUBUAUCUEUFU
    GVEVIHZAIZHZMVEVKMLVDXFVMVQFZBVLJZBVPJZFZBIZHZMLVDJZLXFJZMXMXHAVLJZAVPJZFZAIHZXHMXMXHMAVLVPNXSXM
    XHXHXMXSXKXRBAAXLJAXIBIJZAXJBIJZFXRXIXJBAUHXTXPYAXQBAVLUIBAVPUIUCUAUJUBXHUKUEUFUGXHXNXMXOXHWHWQF
    ZXNVMWHVQWQWKWTUCXNYBXNLUTAIJZLVBAIJZFYBUTVBALUHYCWHYDWQYCLWFAIJZWHUTWFALWMQYELWEAIJZOIHWHWEALOR
    YFWGOAOLCSTUAUAYDLWOAIJZWQVBWOALXBQYGLWNAIJZOIHWQWNALORYHWPOAOLDSTUAUAUCUAUBUAXOXMXOLVHAIZJZBIHX
    MVHALBRYJXKBYJLVFAIZJZLVGAIZJZFXKVFVGALUHYLXIYNXJABLCSABLDSUCUATUAUBUEUFULVEVEXGVKVEUKXGUMOVJGJZ
    UMIHZOIHZVKXGBOCGZJZBODGZJZFZBIZHZOIHYQXEUUDAOOXFJOYIJZBIZHUUDVHAOBRUUEUUBBUUEOYKJZOYMJZFUUBVFVG
    AOUHUUGYSUUHUUAABOCSABODSUCUAZTUAUJUUDYPOUUDUMYRJZUMYTJZFZUMIHYPUUBUULBUMUMUUCJZUMYSBIJZUMUUABIJ
    ZFUULYSUUABUMUHUUNUUJUUOUUKBUMYRUIBUMYTUIUCUAZUJUULYOUMUULUMUUFJZYOUUQUULUUQUUMUULUUEUUBBUMUUIQU
    UPUAUBYOUUQVHABOUMUNUBUATUATUAVKYQOUMVJUDUBUAUEUFUO $.
$}

$( q11_311: PM *11.311, Vol. I (1910) p. 162; Lean PM.q11_311 at ind, ind. $)
${
  $d i ps2 $.
  $d i t $.
  $d i z $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 z $.
  $d ps2 t $.
  $d ps2 w $.
  $d ps2 z $.
  $d t w $.
  $d t x $.
  $d t z $.
  $d u v $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v z $.
  $d w z $.
  q11_311.1 $e |- ( ( ph2 z ) w ) $.
  q11_311.2 $e |- ( ( ps2 z ) w ) $.
  q11_311 $p |- ( ( ( ph2 x ) y ) /\ ( ( ps2 x ) y ) ) $=
    ( tap2 wap v.v tlam wall v.u cv-bap0 cv-sym cv-mp ax-10.11 cv-ball00 cv-bap2a cv-all0
    cv-trans ax-10.1 ax-mp v.t v.i q10_13 )
    BAEIZJZBAFIZJZBKUHJZKLZJZUIUMMZUNAKNEIJZKLMNLZJZUOUQMURCUQKCEIZJZKLZMZCUQJZDVADUSJZDVAJZGVEVDKDU
    SOPQRVCVBVCCUPNLZJZKLMVBUPNCKSVGUTKNKCETUAUBPQRAUQUCUDURAVFJZKLMUOUPNAKSVHULKNKAETUAUBQBUMUCUDKB
    UHOQBUEUJJZUELZJZUKVJMZVKAUEUFFIJZUELMUFLZJZVLVNMVOCVNUECFIZJZUELZMZCVNJZDVRDVPJZDVRJZHWBWAUEDVP
    OPQRVTVSVTCVMUFLZJZUELMVSVMUFCUESWDVQUEUFUECFTUAUBPQRAVNUCUDVOAWCJZUELMVLVMUFAUESWEVIUEUFUEAFTUA
    UBQBVJUCUDUEBUJOQUG $.
$}

$( q11_32: PM *11.32, Vol. I (1910) p. 162; Lean PM.q11_32 at ind, ind. $)
${
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_32 $p |- ( ( fimp2 ph2 ps2 ) -> ( ( all2 ph2 ) -> ( all2 ps2 ) ) ) $=
    ( wfimp2 v.x tap2 wall wi tlam wall2 v.y wap v.v wfimp q10_27 df-fimp cv-ball00 bt-imp0
    cv-bap2a cv-imp cv-trans cv-all0 cv-sym v.u cv-eta0 cv-red0 cv-mp q10_11_27 tlam2 v.t
    cv-cbv0 cv-bap0 cv-bl2 df-all2 df-fimp2 cv-refl qsyl )
    ABCZDAEZFZDBEZFZGZDHZFZAIZBIZGZJURKZJUTKZGZJHZFZDHZFZVDGUQVDGLVMVCLAEZLBEZMZVOFZVPFZGZGLVMKZLVCK
    ZGVOVPNVQWAVTWBVQJVOKZJVPKZGZJHFZWAJVOVPOWAWFWALVJDHZKZJHFWFVJDLJPWHWEJWHLVHDHZKZLVIDHZKZGWEVHVI
    DLQWJWCWLWDDJLARDJLBRSTUATUBTVTUCVOKZUCHFZUCVPKZUCHFZGZWBVRWNVSWPUCVOUDUCVPUDSWBWQWBLUSDHZKZLVAD
    HZKZGWQUSVADLQWSWNXAWPWSLUCURKZUCHFZDHKZWNUSXCDLUCURUDUEXDLXBDHKZUCHFWNXBDLUCPXEWMUCDUCLARUATTXA
    LUCUTKZUCHFZDHKZWPVAXGDLUCUTUDUEXHLXFDHKZUCHFWPXFDLUCPXIWOUCDUCLBRUATTSTUBTSUFUGVNUQVDVDVNDVKUHZ
    IZUQVNUIUCXJEKZUIHFZUCHFZXKVNJUCAEZKZJUCBEZKZGZJHZFZUCHFXNVLYADUCUCVMKUCWGKZJHZFYAVJDUCJPYBXSJYB
    UCWIKZUCWKKZGXSVHVIDUCQYDXPYEXRDJUCARDJUCBRSTZUATUJYAXMUCYAUIXOKZUIXQKZGZUIHFXMXSYIJUIUIXTKZUIXP
    JHKZUIXRJHKZGYIXPXRJUIQYKYGYLYHJUIXOUKJUIXQUKSTZUJYIXLUIYIUIYCKZXLYNYIYNYJYIYBXSJUIYFUEYMTUBXLYN
    VJDJUCUIULUBTUATUATXKXNUCUIXJUMUBTUQXKDJABUNUBTVDUOSUFWRWTMZWRFZWTFZGZGVDVGGWRWTNYOVDYRVGYOUCWRK
    ZUCWTKZGZUCHFZVDUCWRWTOUUBYGUIHFZYHUIHFZGZUCHFZVDUUAUUEUCYSUUCYTUUDYSUCUIURKZUIHFZDHKZUUCUSUUHDU
    CUIURUDUEUUIUCUUGDHKZUIHFUUCUUGDUCUIPUUJYGUIDUIUCARUATTYTUCUIUTKZUIHFZDHKZUUDVAUULDUCUIUTUDUEUUM
    UCUUKDHKZUIHFUUDUUKDUCUIPUUNYHUIDUIUCBRUATTSZUAVDUUFVBUUEDUCUCVCKUUAUUEUSVADUCQUUOTUJUBTTYPVEYQV
    FYPVHJHFZDHFZVEUSUUPDJURUDUAVEUUQDJAUMUBTYQVIJHFZDHFZVFVAUURDJUTUDUAVFUUSDJBUMUBTSSUFUP $.
$}

$( q11_33: PM *11.33, Vol. I (1910) p. 162; Lean PM.q11_33 at ind, ind. $)
${
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_33 $p |- ( ( fiff2 ph2 ps2 ) -> ( ( all2 ph2 ) <-> ( all2 ps2 ) ) ) $=
    ( wfiff2 v.x tap2 wall wb tlam wall2 v.y wap wi v.v wfiff q10_271 df-fiff cv-ball00 bt-iff0
    cv-bap2a cv-iff cv-trans cv-all0 cv-sym v.u cv-eta0 cv-red0 cv-imp cv-mp q10_11_27 tlam2
    v.t cv-cbv0 cv-bap0 cv-bl2 df-all2 df-fiff2 cv-refl qsyl )
    ABCZDAEZFZDBEZFZGZDHZFZAIZBIZGZJUTKZJVBKZGZJHZFZDHZFZVFLUSVFLMVOVEMAEZMBEZNZVQFZVRFZGZLMVOKZMVEK
    ZLVQVROVSWCWBWDVSJVQKZJVRKZGZJHFZWCJVQVRPWCWHWCMVLDHZKZJHFWHVLDMJQWJWGJWJMVJDHZKZMVKDHZKZGWGVJVK
    DMRWLWEWNWFDJMASDJMBSTUAUBUAUCUAWBUDVQKZUDHFZUDVRKZUDHFZGZWDVTWPWAWRUDVQUEUDVRUETWDWSWDMVADHZKZM
    VCDHZKZGWSVAVCDMRXAWPXCWRXAMUDUTKZUDHFZDHKZWPVAXEDMUDUTUEUFXFMXDDHKZUDHFWPXDDMUDQXGWOUDDUDMASUBU
    AUAXCMUDVBKZUDHFZDHKZWRVCXIDMUDVBUEUFXJMXHDHKZUDHFWRXHDMUDQXKWQUDDUDMBSUBUAUATUAUCUAUGUHUIVPUSVF
    VFVPDVMUJZIZUSVPUKUDXLEKZUKHFZUDHFZXMVPJUDAEZKZJUDBEZKZGZJHZFZUDHFXPVNYCDUDUDVOKUDWIKZJHZFYCVLDU
    DJQYDYAJYDUDWKKZUDWMKZGYAVJVKDUDRYFXRYGXTDJUDASDJUDBSTUAZUBUAULYCXOUDYCUKXQKZUKXSKZGZUKHFXOYAYKJ
    UKUKYBKZUKXRJHKZUKXTJHKZGYKXRXTJUKRYMYIYNYJJUKXQUMJUKXSUMTUAZULYKXNUKYKUKYEKZXNYPYKYPYLYKYDYAJUK
    YHUFYOUAUCXNYPVLDJUDUKUNUCUAUBUAUBUAXMXPUDUKXLUOUCUAUSXMDJABUPUCUAVFUQUGUHWTXBNZWTFZXBFZGZLVFVIL
    WTXBOYQVFYTVIYQUDWTKZUDXBKZGZUDHFZVFUDWTXBPUUDYIUKHFZYJUKHFZGZUDHFZVFUUCUUGUDUUAUUEUUBUUFUUAUDUK
    UTKZUKHFZDHKZUUEVAUUJDUDUKUTUEUFUUKUDUUIDHKZUKHFUUEUUIDUDUKQUULYIUKDUKUDASUBUAUAUUBUDUKVBKZUKHFZ
    DHKZUUFVCUUNDUDUKVBUEUFUUOUDUUMDHKZUKHFUUFUUMDUDUKQUUPYJUKDUKUDBSUBUAUATZUBVFUUHVDUUGDUDUDVEKUUC
    UUGVAVCDUDRUUQUAULUCUAUAYRVGYSVHYRVJJHFZDHFZVGVAUURDJUTUEUBVGUUSDJAUOUCUAYSVKJHFZDHFZVHVCUUTDJVB
    UEUBVHUVADJBUOUCUATUGUHUR $.
$}

$( q11_34: PM *11.34, Vol. I (1910) p. 162; Lean PM.q11_34 at ind, ind. $)
${
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i x $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_34 $p |- ( ( fimp2 ph2 ps2 ) -> ( ( ex2 ph2 ) -> ( ex2 ps2 ) ) ) $=
    ( wfimp2 v.x tap2 wex wi tlam wall wex2 v.y wap v.v wfimp q10_28 df-fimp cv-ball00 bt-imp0
    cv-bap2a cv-imp cv-trans cv-all0 cv-sym v.u wn df-ex cv-red0 cv-bneg0 cv-neg cv-mp
    q10_11_27 tlam2 wall2 v.t cv-cbv0 cv-bap0 cv-bl2 df-all2 df-fimp2 cv-refl v.i df-ex2 qsyl )
    ABCZDAEZFZDBEZFZGZDHZIZAJZBJZGZKVELZKVGLZGZKHZIZDHZIZVKGVDVKGMVTVJMAEZMBEZNZWBFZWCFZGZGMVTLZMVJL
    ZGWBWCOWDWHWGWIWDKWBLZKWCLZGZKHIZWHKWBWCPWHWMWHMVQDHZLZKHIWMVQDMKQWOWLKWOMVODHZLZMVPDHZLZGWLVOVP
    DMRWQWJWSWKDKMASDKMBSTUAUBUAUCUAWGUDWBLZUEZUDHIZUEZUDWCLZUEZUDHIZUEZGZWIWEXCWFXGUDWBUFUDWCUFTWIX
    HWIMVFDHZLZMVHDHZLZGXHVFVHDMRXJXCXLXGXJMUDVELZUEZUDHZIZUEZDHZLZXCVFXQDMUDVEUFZUGXSMXPDHZLZUEXCXP
    DMUHYBXBYBMXNDHLZUDHIXBXNDMUDQYCXAUDYCMXMDHLZUEXAXMDMUHYDWTDUDMASUIUAUBUAUIUAUAXLMUDVGLZUEZUDHZI
    ZUEZDHZLZXGVHYIDMUDVGUFZUGYKMYHDHZLZUEXGYHDMUHYNXFYNMYFDHLZUDHIXFYFDMUDQYOXEUDYOMYEDHLZUEXEYEDMU
    HYPXDDUDMBSUIUAUBUAUIUAUATUAUCUATUJUKWAVDVKVKWADVRULZUMZVDWAUNUDYQELZUNHIZUDHIZYRWAKUDAEZLZKUDBE
    ZLZGZKHZIZUDHIUUAVSUUHDUDUDVTLUDWNLZKHZIUUHVQDUDKQUUIUUFKUUIUDWPLZUDWRLZGUUFVOVPDUDRUUKUUCUULUUE
    DKUDASDKUDBSTUAZUBUAUOUUHYTUDUUHUNUUBLZUNUUDLZGZUNHIYTUUFUUPKUNUNUUGLZUNUUCKHLZUNUUEKHLZGUUPUUCU
    UEKUNRUURUUNUUSUUOKUNUUBUPKUNUUDUPTUAZUOUUPYSUNUUPUNUUJLZYSUVAUUPUVAUUQUUPUUIUUFKUNUUMUGUUTUAUCY
    SUVAVQDKUDUNUQUCUAUBUAUBUAYRUUAUDUNYQURUCUAVDYRDKABUSUCUAVKUTTUJXIXKNZXIFZXKFZGZGVKVNGXIXKOUVBVK
    UVEVNUVBUDXILZUDXKLZGZUDHIZVKUDXIXKPUVIUUNUEZUNHZIZUEZUUOUEZUNHZIZUEZGZUDHIZVKUVHUVRUDUVFUVMUVGU
    VQUVFUDXRLZUVMVFXQDUDXTUGUVTUDYALZUEUVMXPDUDUHUWAUVLUWAUDUNVELZUEZUNHIZDHLZUVLXPUWDDUDXNUWCUDUNU
    NXOLUNXMUDHLZUEUWCXMUDUNUHUWFUWBUDUNVEUPUIUAUOUGUWEUDUWCDHLZUNHIUVLUWCDUDUNQUWGUVJUNUWGUDUWBDHLZ
    UEUVJUWBDUDUHUWHUUNDUNUDASUIUAUBUAUAUIUAUAZUVGUDYJLZUVQVHYIDUDYLUGUWJUDYMLZUEUVQYHDUDUHUWKUVPUWK
    UDUNVGLZUEZUNHIZDHLZUVPYHUWNDUDYFUWMUDUNUNYGLUNYEUDHLZUEUWMYEUDUNUHUWPUWLUDUNVGUPUIUAUOUGUWOUDUW
    MDHLZUNHIUVPUWMDUDUNQUWQUVNUNUWQUDUWLDHLZUEUVNUWLDUDUHUWRUUODUNUDBSUIUAUBUAUAUIUAUAZTZUBVKUVSVIU
    VRDUDUDVJLUVHUVRVFVHDUDRUWTUAUOUCUAUAUVCVLUVDVMUVCUVFUEZUDHZIZUEZVLUDXIUFUXDDUUBLDHZFZUDHZFZVLUX
    DUNUXGLZUEZUNHIZUEZUXHUXCUXKUXCVAUNAELZUEZVAHIZUEZUEZUNHIUXKUXAUXQUDUNUNUXBLUNUVFUDHLZUEUXQUVFUD
    UNUHUXRUXPUXRUNUVMUDHLZUXPUVFUVMUDUNUWIUGUXSUNUVLUDHLZUEUXPUVLUDUNUHUXTUXOUXTUNVAUUBLZUEZVAHIZUD
    HLZUXOUVLUYCUDUNUVJUYBUNVAVAUVKLVAUUNUNHLZUEUYBUUNUNVAUHUYEUYAUNVAUUBUPZUIUAUOUGUYDUNUYBUDHLZVAH
    IUXOUYBUDUNVAQUYGUXNVAUYGUNUYAUDHLZUEUXNUYAUDUNUHUYHUXMUDVAUNASUIUAUBUAZUAUIUAUAUIUAUOUXQUXJUNUX
    PUXIUXIUXPUXIUNUNUXELZUEZUNHZIZUEZUDHLZUXPUXFUYNUDUNUNUXEUFUGUYOUNUYMUDHLZUEUXPUYMUDUNUHUYPUXOUY
    PUYDUXOUYMUYCUDUNUYKUYBUNVAVAUYLLVAUYJUNHLZUEUYBUYJUNVAUHUYQUYAUYQUYEUYAUYJUUNUNVADUNUUBUPUGUYFU
    AUIUAUOUGUYIUAUIUAUAUCUIUBUAUIUXHUXLUNUXGUFUCUAVLUXHUDDAVBUCUAUAUVDUVGUEZUDHZIZUEZVMUDXKUFVUADUU
    DLDHZFZUDHZFZVMVUAUNVUDLZUEZUNHIZUEZVUEUYTVUHUYTVAUNBELZUEZVAHIZUEZUEZUNHIVUHUYRVUNUDUNUNUYSLUNU
    VGUDHLZUEVUNUVGUDUNUHVUOVUMVUOUNUVQUDHLZVUMUVGUVQUDUNUWSUGVUPUNUVPUDHLZUEVUMUVPUDUNUHVUQVULVUQUN
    VAUUDLZUEZVAHIZUDHLZVULUVPVUTUDUNUVNVUSUNVAVAUVOLVAUUOUNHLZUEVUSUUOUNVAUHVVBVURUNVAUUDUPZUIUAUOU
    GVVAUNVUSUDHLZVAHIVULVUSUDUNVAQVVDVUKVAVVDUNVURUDHLZUEVUKVURUDUNUHVVEVUJUDVAUNBSUIUAUBUAZUAUIUAU
    AUIUAUOVUNVUGUNVUMVUFVUFVUMVUFUNUNVUBLZUEZUNHZIZUEZUDHLZVUMVUCVVKUDUNUNVUBUFUGVVLUNVVJUDHLZUEVUM
    VVJUDUNUHVVMVULVVMVVAVULVVJVUTUDUNVVHVUSUNVAVAVVILVAVVGUNHLZUEVUSVVGUNVAUHVVNVURVVNVVBVURVVGUUOU
    NVADUNUUDUPUGVVCUAUIUAUOUGVVFUAUIUAUAUCUIUBUAUIVUEVUIUNVUDUFUCUAVMVUEUDDBVBUCUAUATTUJVC $.
$}

$( q11_341: PM *11.341, Vol. I (1910) p. 162; Lean PM.q11_341 at ind, ind. $)
${
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i x $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_341 $p |- ( ( fiff2 ph2 ps2 ) -> ( ( ex2 ph2 ) <-> ( ex2 ps2 ) ) ) $=
    ( wfiff2 v.x tap2 wex wb tlam wall wex2 v.y wap wi v.v wfiff q10_281 df-fiff cv-ball00
    bt-iff0 cv-bap2a cv-iff cv-trans cv-all0 cv-sym v.u wn df-ex cv-red0 cv-bneg0 cv-neg cv-imp
    cv-mp q10_11_27 tlam2 wall2 v.t cv-cbv0 cv-bap0 cv-bl2 df-all2 df-fiff2 cv-refl v.i df-ex2
    qsyl )
    ABCZDAEZFZDBEZFZGZDHZIZAJZBJZGZKVGLZKVILZGZKHZIZDHZIZVMMVFVMMNWBVLNAEZNBEZOZWDFZWEFZGZMNWBLZNVLL
    ZMWDWEPWFWJWIWKWFKWDLZKWELZGZKHIZWJKWDWEQWJWOWJNVSDHZLZKHIWOVSDNKRWQWNKWQNVQDHZLZNVRDHZLZGWNVQVR
    DNSWSWLXAWMDKNATDKNBTUAUBUCUBUDUBWIUEWDLZUFZUEHIZUFZUEWELZUFZUEHIZUFZGZWKWGXEWHXIUEWDUGUEWEUGUAW
    KXJWKNVHDHZLZNVJDHZLZGXJVHVJDNSXLXEXNXIXLNUEVGLZUFZUEHZIZUFZDHZLZXEVHXSDNUEVGUGZUHYANXRDHZLZUFXE
    XRDNUIYDXDYDNXPDHLZUEHIXDXPDNUERYEXCUEYENXODHLZUFXCXODNUIYFXBDUENATUJUBUCUBUJUBUBXNNUEVILZUFZUEH
    ZIZUFZDHZLZXIVJYKDNUEVIUGZUHYMNYJDHZLZUFXIYJDNUIYPXHYPNYHDHLZUEHIXHYHDNUERYQXGUEYQNYGDHLZUFXGYGD
    NUIYRXFDUENBTUJUBUCUBUJUBUBUAUBUDUBUKULUMWCVFVMVMWCDVTUNZUOZVFWCUPUEYSELZUPHIZUEHIZYTWCKUEAEZLZK
    UEBEZLZGZKHZIZUEHIUUCWAUUJDUEUEWBLUEWPLZKHZIUUJVSDUEKRUUKUUHKUUKUEWRLZUEWTLZGUUHVQVRDUESUUMUUEUU
    NUUGDKUEATDKUEBTUAUBZUCUBUQUUJUUBUEUUJUPUUDLZUPUUFLZGZUPHIUUBUUHUURKUPUPUUILZUPUUEKHLZUPUUGKHLZG
    UURUUEUUGKUPSUUTUUPUVAUUQKUPUUDURKUPUUFURUAUBZUQUURUUAUPUURUPUULLZUUAUVCUURUVCUUSUURUUKUUHKUPUUO
    UHUVBUBUDUUAUVCVSDKUEUPUSUDUBUCUBUCUBYTUUCUEUPYSUTUDUBVFYTDKABVAUDUBVMVBUKULXKXMOZXKFZXMFZGZMVMV
    PMXKXMPUVDVMUVGVPUVDUEXKLZUEXMLZGZUEHIZVMUEXKXMQUVKUUPUFZUPHZIZUFZUUQUFZUPHZIZUFZGZUEHIZVMUVJUVT
    UEUVHUVOUVIUVSUVHUEXTLZUVOVHXSDUEYBUHUWBUEYCLZUFUVOXRDUEUIUWCUVNUWCUEUPVGLZUFZUPHIZDHLZUVNXRUWFD
    UEXPUWEUEUPUPXQLUPXOUEHLZUFUWEXOUEUPUIUWHUWDUEUPVGURUJUBUQUHUWGUEUWEDHLZUPHIUVNUWEDUEUPRUWIUVLUP
    UWIUEUWDDHLZUFUVLUWDDUEUIUWJUUPDUPUEATUJUBUCUBUBUJUBUBZUVIUEYLLZUVSVJYKDUEYNUHUWLUEYOLZUFUVSYJDU
    EUIUWMUVRUWMUEUPVILZUFZUPHIZDHLZUVRYJUWPDUEYHUWOUEUPUPYILUPYGUEHLZUFUWOYGUEUPUIUWRUWNUEUPVIURUJU
    BUQUHUWQUEUWODHLZUPHIUVRUWODUEUPRUWSUVPUPUWSUEUWNDHLZUFUVPUWNDUEUIUWTUUQDUPUEBTUJUBUCUBUBUJUBUBZ
    UAZUCVMUWAVKUVTDUEUEVLLUVJUVTVHVJDUESUXBUBUQUDUBUBUVEVNUVFVOUVEUVHUFZUEHZIZUFZVNUEXKUGUXFDUUDLDH
    ZFZUEHZFZVNUXFUPUXILZUFZUPHIZUFZUXJUXEUXMUXEVCUPAELZUFZVCHIZUFZUFZUPHIUXMUXCUXSUEUPUPUXDLUPUVHUE
    HLZUFUXSUVHUEUPUIUXTUXRUXTUPUVOUEHLZUXRUVHUVOUEUPUWKUHUYAUPUVNUEHLZUFUXRUVNUEUPUIUYBUXQUYBUPVCUU
    DLZUFZVCHIZUEHLZUXQUVNUYEUEUPUVLUYDUPVCVCUVMLVCUUPUPHLZUFUYDUUPUPVCUIUYGUYCUPVCUUDURZUJUBUQUHUYF
    UPUYDUEHLZVCHIUXQUYDUEUPVCRUYIUXPVCUYIUPUYCUEHLZUFUXPUYCUEUPUIUYJUXOUEVCUPATUJUBUCUBZUBUJUBUBUJU
    BUQUXSUXLUPUXRUXKUXKUXRUXKUPUPUXGLZUFZUPHZIZUFZUEHLZUXRUXHUYPUEUPUPUXGUGUHUYQUPUYOUEHLZUFUXRUYOU
    EUPUIUYRUXQUYRUYFUXQUYOUYEUEUPUYMUYDUPVCVCUYNLVCUYLUPHLZUFUYDUYLUPVCUIUYSUYCUYSUYGUYCUYLUUPUPVCD
    UPUUDURUHUYHUBUJUBUQUHUYKUBUJUBUBUDUJUCUBUJUXJUXNUPUXIUGUDUBVNUXJUEDAVDUDUBUBUVFUVIUFZUEHZIZUFZV
    OUEXMUGVUCDUUFLDHZFZUEHZFZVOVUCUPVUFLZUFZUPHIZUFZVUGVUBVUJVUBVCUPBELZUFZVCHIZUFZUFZUPHIVUJUYTVUP
    UEUPUPVUALUPUVIUEHLZUFVUPUVIUEUPUIVUQVUOVUQUPUVSUEHLZVUOUVIUVSUEUPUXAUHVURUPUVRUEHLZUFVUOUVRUEUP
    UIVUSVUNVUSUPVCUUFLZUFZVCHIZUEHLZVUNUVRVVBUEUPUVPVVAUPVCVCUVQLVCUUQUPHLZUFVVAUUQUPVCUIVVDVUTUPVC
    UUFURZUJUBUQUHVVCUPVVAUEHLZVCHIVUNVVAUEUPVCRVVFVUMVCVVFUPVUTUEHLZUFVUMVUTUEUPUIVVGVULUEVCUPBTUJU
    BUCUBZUBUJUBUBUJUBUQVUPVUIUPVUOVUHVUHVUOVUHUPUPVUDLZUFZUPHZIZUFZUEHLZVUOVUEVVMUEUPUPVUDUGUHVVNUP
    VVLUEHLZUFVUOVVLUEUPUIVVOVUNVVOVVCVUNVVLVVBUEUPVVJVVAUPVCVCVVKLVCVVIUPHLZUFVVAVVIUPVCUIVVPVUTVVP
    VVDVUTVVIUUQUPVCDUPUUFURUHVVEUBUJUBUQUHVVHUBUJUBUBUDUJUCUBUJVUGVUKUPVUFUGUDUBVOVUGUEDBVDUDUBUBUA
    UKULVE $.
$}

$( q11_35: PM *11.35, Vol. I (1910) p. 162; Lean PM.q11_35 at ind, ind. $)
${
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_35 $p |- ( ( all2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) -> p ) ) ) ) <-> ( ( ex2 ph2 ) -> p ) ) $=
    ( tap2 wap wi tlam tlam2 wall2 wex wall wex2 wb v.v q10_23 bt-imp0 cv-bap0 cv-bvac0 cv-imp
    cv-trans cv-cbv0 cv-sym cv-ball00 cv-bap2a cv-all0 v.u wn df-ex cv-refl cv-red0 cv-bneg0
    cv-neg cv-iff cv-mp q10_11_271 v.t cv-bl2 df-all2 v.i df-ex2 qiffTrans )
    BCBDEZFZAGZCHZIZJZVCKZAGZBHZLZDMZAGZVFLZBHZLZVLNVHVLNOVPVKBODEZFZAGZBHLZVRKZAGZNOVPFZOVKFZNABVRP
    WAWDWCWEWACVRFZAGZCHZLZWDWIWAWGVTCBBWHFBWFCHFZBACHZFZGVTWFACBQWJVSWLACBVRRACBSTUAUBUCWDWIWDOVEBH
    ZFZCHLWIVEBOCUDWNWGCWNOVDBHZFZOABHZFZGWGVDABOQWPWFWRABCODUEABOSZTUAUFUAUCUAWCUGVRFZUHZUGHZLZUHZA
    GZWEWBXDAAUGVRUIZAUJZTWEXEWEOVIBHFZWRGXEVIABOQXHXDWRAXHOUGVCFZUHZUGHLZUHZBHFZXDVIXLBOUGVCUIZUKXM
    OXKBHFZUHXDXKBOULXOXCXOOXJBHFZUGHLXCXJBOUGUDXPXAUGXPOXIBHFZUHXAXIBOULXQWTBUGODUEUMUAUFUAUMUAUAWS
    TUAUCUAUNUOUPVQVHVLVLVQUQUGVGEFZUQHLZUGHLZVHVQCUGDEZFZAGZCHZLZUGHLXTVOYEBUGUGVPFUGWMFZCHZLYEVEBU
    GCUDYFYCCYFUGWOFZUGWQFZGYCVDABUGQYHYBYIABCUGDUEABUGSTUAZUFUAUBYEXSUGYEUQYAFZAGZUQHLXSYCYLCUQUQYD
    FZUQYBCHFZUQWKFZGYLYBACUQQYNYKYOACUQYARACUQSTUAZUBYLXRUQYLUQYGFZXRYQYLYQYMYLYFYCCUQYJUKYPUAUCXRY
    QVEBCUGUQURUCUAUFUAUFUAVHXTUGUQVGUSUCUAVLUJUNUOBWBOHZFZAGZBHLZYRKZAGZNVLVNNABYRPUUAVLUUCVNYTVJBY
    SVIAAYSXLVIYSBXDOHZFZXLWBXDOBXFUKUUEBXCOHZFZUHXLXCOBULUUGXKUUGBXAOHFZUGHLXKXAOBUGUDUUHXJUGUUHBWT
    OHFZUHXJWTOBULUUIXIOUGBDUEUMUAUFUAUMUAUAVIXLXNUCUAXGTUFUUBVMAAUUBUGYRFZUHZUGHZLZUHZVMUGYRUIUUNOY
    AFOHZKZUGHZKZVMUUNUQUUQFZUHZUQHLZUHZUURUUMUVAUUMUTUQDEFZUHZUTHLZUHZUHZUQHLUVAUUKUVGUGUQUQUULFUQU
    UJUGHFZUHUVGUUJUGUQULUVHUVFUVHUQYKUHZUQHZLZUHZUGHFZUVFUUJUVLUGUQUUJUGUUDFZUVLWBXDOUGXFUKUVNUGUUF
    FZUHUVLXCOUGULUVOUVKUVOUGUQVRFZUHZUQHLZOHFZUVKXCUVROUGXAUVQUGUQUQXBFUQWTUGHFZUHUVQWTUGUQULUVTUVP
    UGUQVRRUMUAUBUKUVSUGUVQOHFZUQHLUVKUVQOUGUQUDUWAUVIUQUWAUGUVPOHFZUHUVIUVPOUGULUWBYKOUQUGDUEUMUAUF
    UAUAUMUAUAUKUVMUQUVKUGHFZUHUVFUVKUGUQULUWCUVEUWCUQUTYAFZUHZUTHLZUGHFZUVEUVKUWFUGUQUVIUWEUQUTUTUV
    JFUTYKUQHFZUHUWEYKUQUTULUWHUWDUQUTYARZUMUAUBUKUWGUQUWEUGHFZUTHLUVEUWEUGUQUTUDUWJUVDUTUWJUQUWDUGH
    FZUHUVDUWDUGUQULUWKUVCUGUTUQDUEUMUAUFUAZUAUMUAUAUMUAUBUVGUUTUQUVFUUSUUSUVFUUSUQUQUUOFZUHZUQHZLZU
    HZUGHFZUVFUUPUWQUGUQUQUUOUIUKUWRUQUWPUGHFZUHUVFUWPUGUQULUWSUVEUWSUWGUVEUWPUWFUGUQUWNUWEUQUTUTUWO
    FUTUWMUQHFZUHUWEUWMUQUTULUWTUWDUWTUWHUWDUWMYKUQUTOUQYARUKUWIUAUMUAUBUKUWLUAUMUAUAUCUMUFUAUMUURUV
    BUQUUQUIUCUAVMUURUGODVAUCUAUAXGTUNUOVB $.
$}

$( q11_36: PM *11.36, Vol. I (1910) p. 162; Lean PM.q11_36 at ind, ind. $)
${
  $d ph2 x $.
  $d ph2 y $.
  $d x y $.
  $d y z $.
  q11_36 $p |- ( ( ( ph2 z ) w ) -> ( ex2 ph2 ) ) $=
    ( tap2 wap v.x v.y wn tlam tlam2 wall2 wex2 wi q11_1 cv-refl cv-bl2 cv-bneg0 cv-bap2a
    cv-neg cv-trans cv-red0 cv-bap0 cv-imp cv-mp t2_03 ax-mp q11_22 qiffMpr qsyl )
    BACDZEZFGFCDEZHZGIJZKZHZCLZUOUKHZMZUKUPMUOBAUNDEZMUSABUNNUOUOUTURUOOUTBAUMFIEZGIEZURUMFGABPVBBGU
    JEZHZGIEZURVAVDGBVAAULFIEZHVDULFAQVFVCFGACRSTUAVEBVCGIEZHURVCGBQVGUKGBUJUBSTTTUCUDUOUKUEUFUQUPFG
    CUGUHUI $.
$}

$( q11_37: PM *11.37, Vol. I (1910) p. 162; Lean PM.q11_37 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_37 $p |- ( ( ( fimp2 ph2 ps2 ) /\ ( fimp2 ps2 ch2 ) ) -> ( fimp2 ph2 ch2 ) ) $=
    ( wfimp2 wa v.x v.y tap2 wap wi tlam tlam2 wall2 v.u v.v wb q11_31 wall df-all2 v.t
    cv-ball00 cv-bl2 cv-red0 bt-imp0 cv-bap2a cv-imp cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym
    cv-and v.i bt-and0 cv-iff cv-mp qiffMp v.j df-fimp2 cv-refl t3_33 q11_11 q11_32 v.k ax-mp
    qsyl )
    ABDZBCDZEZFGFAHZIZGFBHZIZJZVMGFCHZIZJZEZGKLZMZACDZFVNGKLZMZFVQGKLZMZEZVTJVIVTJWFVTNONAHZIZONBHZI
    ZJZOKLZMZNWJONCHZIZJZOKLZMZEZFGFWLHIZGFWQHIZEZGKLZMZPWFVTPFGWLWQQWSWFXDVTWMWCWRWEWMWTGKRZFKZRZWC
    FGWLSXGONWBHIZOKRZNKZRZWCXGOTAHZIZOTBHZIZJZOKZRZTKRZXKXGGXLIZGXNIZJZGKZRZTKRXSXEYDFTTXFITWTFKIZG
    KRYDWTFTGUAYEYBGYETGFWKNKZIZOKIZFKIZYBWTYHFTWKNOFGUBUCYITVNFKZIZYBYHVNFTYHGOVJIZOVLIZJZOKIZVNYGY
    NOGYGFWHNKZIZFWJNKZIZJYNWHWJNFUDYQYLYSYMNOFAUENOFBUEZUFUGUCYOGYLOKIZGYMOKIZJVNYLYMOGUDUUAVKUUBVM
    OGVJUHOGVLUHZUFUGUGUCYKTVKFKZIZTVMFKZIZJYBVKVMFTUDUUEXTUUGYAFGTAUEZFGTBUEZUFUGZUGUGZUIUGUJYDXRTX
    RYDXPYBOGGXQIGXMOKIZGXOOKIZJYBXMXOOGUDUULXTUUMYAOGXLUHOGXNUHZUFUGUJUKUIUGXKXSXIXRNTTXJITXHNKIZOK
    RXRXHNTOUAUUOXPOUUOTONYJIZGKIZNKIZXPXHUUQNTVNFGNOUBUCUURTYFIZXPUUQWKNTUUQOGWGIZGWIIZJZGKIZWKUUPU
    VBGOUUPNUUDIZNUUFIZJUVBVKVMFNUDUVDUUTUVEUVAFGNAUEFGNBUEZUFUGUCUVCOUUTGKIZOUVAGKIZJWKUUTUVAGOUDUV
    GWHUVHWJGOWGUHGOWIUHZUFUGUGUCUUSTYPIZTYRIZJXPWHWJNTUDUVJXMUVKXONOTAUENOTBUEZUFUGUGUGUIUGUJUKUGWC
    XKNOWBSUKUGUGWRXAGKRZFKZRZWEFGWQSUVOONWDHIZOKRZNKZRZWEUVOXOOTCHZIZJZOKZRZTKRZUVSUVOYAGUVTIZJZGKZ
    RZTKRUWEUVMUWIFTTUVNITXAFKIZGKRUWIXAFTGUAUWJUWGGUWJTGFWPNKZIZOKIZFKIZUWGXAUWMFTWPNOFGUBUCUWNTVQF
    KZIZUWGUWMVQFTUWMGYMOVOIZJZOKIZVQUWLUWROGUWLYSFWONKZIZJUWRWJWONFUDYSYMUXAUWQYTNOFCUEUFUGUCUWSUUB
    GUWQOKIZJVQYMUWQOGUDUUBVMUXBVPUUCOGVOUHUFUGUGUCUWPUUGTVPFKZIZJUWGVMVPFTUDUUGYAUXDUWFUUIFGTCUEZUF
    UGZUGUGZUIUGUJUWIUWDTUWDUWIUWBUWGOGGUWCIUUMGUWAOKIZJUWGXOUWAOGUDUUMYAUXHUWFUUNOGUVTUHUFUGUJUKUIU
    GUVSUWEUVQUWDNTTUVRITUVPNKIZOKRUWDUVPNTOUAUXIUWBOUXITONUWOIZGKIZNKIZUWBUVPUXKNTVQFGNOUBUCUXLTUWK
    IZUWBUXKWPNTUXKOUVAGWNIZJZGKIZWPUXJUXOGOUXJUVENUXCIZJUXOVMVPFNUDUVEUVAUXQUXNUVFFGNCUEUFUGUCUXPUV
    HOUXNGKIZJWPUVAUXNGOUDUVHWJUXRWOUVIGOWNUHUFUGUGUCUXMUVKTUWTIZJUWBWJWONTUDUVKXOUXSUWAUVLNOTCUEUFU
    GUGUGUIUGUJUKUGWEUVSNOWDSUKUGUGULXDUMTXCHIZUMKRZTKRZVTTUMXCSUYBUMTVSHIZUMKRZTKRZVTUYAUYDTUXTUYCU
    MUXTUMTXBFKIZGKIZUYCXBFGTUMUBUYGUMXLIZUMXNIZJZUYIUMUVTIZJZEZUYCUYGUMYBUWGEZGKIZUYMUYFUYNGUMUYFYE
    UWJEUYNWTXAFTUNYEYBUWJUWGUUKUXGULUGUCUYOUMYCIZUMUWHIZEUYMYBUWGGUMUNUYPUYJUYQUYLUYPUMXTGKIZUMYAGK
    IZJUYJXTYAGUMUDUYRUYHUYSUYIGUMXLUHZGUMXNUHZUFUGZUYQUYSUMUWFGKIZJUYLYAUWFGUMUDUYSUYIVUCUYKVUAGUMU
    VTUHZUFUGZULUGZUGUYMUMTVRFKZIZGKIZUYCVUIUYMVUIUYOUYMVUHUYNGUMVUHYKUWPEUYNVNVQFTUNYKYBUWPUWGUUJUX
    FULUGUCVUFUGZUKUYCVUIVRFGTUMUBZUKUGUGUGUIUIVTUYETUMVSSUKUGUGUOUPUQWFVIVTVTWCVGWEVHWCUMTWBHIZUMKR
    ZTKZRZVGTUMWBSVUOTUYJUMKLZMZVGVUOGFVUPHIZGKRZFKZRZVUQVUOGURAHZIZGURBHZIZJZGKZRZURKRZVVAVUOUMVVBI
    ZUMVVDIZJZUMKZRZURKRVVIVUMVVNTURURVUNIURVULTKIZUMKRVVNVULTURUMUAVVOVVLUMVVOURUMYKGKIZTKIZVVLVULV
    VPTURVNFGTUMUBUCVVQURUYJTKZIZVVLVVPUYJTURVVPUYPUYJYKYBGUMUUJUCVUBUGUCVVSURUYHTKZIZURUYITKZIZJVVL
    UYHUYITURUDVWAVVJVWCVVKTUMURAUEZTUMURBUEZUFUGZUGUGUIUGUJVVNVVHURVVHVVNVVFVVLGUMUMVVGIUMVVCGKZIZU
    MVVEGKZIZJVVLVVCVVEGUMUDVWHVVJVWJVVKGUMVVBUHZGUMVVDUHZUFUGUJUKUIUGVVAVVIVUSVVHFURURVUTIURVURFKIZ
    GKRVVHVURFURGUAVWMVVFGVWMURGFVVRIZUMKIZFKIZVVFVURVWOFURUYJTUMFGUBUCVWPURYJIZVVFVWOVNFURVWOGUMVJI
    ZUMVLIZJZUMKIZVNVWNVWTUMGVWNFVVTIZFVWBIZJVWTUYHUYITFUDVXBVWRVXCVWSTUMFAUEZTUMFBUEZUFUGUCVXAGVWRU
    MKIZGVWSUMKIZJVNVWRVWSUMGUDVXFVKVXGVMUMGVJUHZUMGVLUHZUFUGUGUCVWQURUUDIZURUUFIZJVVFVKVMFURUDVXJVV
    CVXKVVEFGURAUEZFGURBUEZUFUGZUGUGUIUGUJUKUGVUQVVAFGVUPSUKUGVGVUQTUMABUSUKUGUGWEUMTWDHIZUMKRZTKZRZ
    VHTUMWDSVXRTUYLUMKLZMZVHVXRGFVXSHIZGKRZFKZRZVXTVXRVVEGURCHZIZJZGKZRZURKRZVYDVXRVVKUMVYEIZJZUMKZR
    ZURKRVYJVXPVYNTURURVXQIURVXOTKIZUMKRVYNVXOTURUMUAVYOVYLUMVYOURUMUWPGKIZTKIZVYLVXOVYPTURVQFGTUMUB
    UCVYQURUYLTKZIZVYLVYPUYLTURVYPUYQUYLUWPUWGGUMUXFUCVUEUGUCVYSVWCURUYKTKZIZJVYLUYIUYKTURUDVWCVVKWU
    AVYKVWETUMURCUEZUFUGZUGUGUIUGUJVYNVYIURVYIVYNVYGVYLGUMUMVYHIVWJUMVYFGKZIZJVYLVVEVYFGUMUDVWJVVKWU
    EVYKVWLGUMVYEUHZUFUGUJUKUIUGVYDVYJVYBVYIFURURVYCIURVYAFKIZGKRVYIVYAFURGUAWUGVYGGWUGURGFVYRIZUMKI
    ZFKIZVYGVYAWUIFURUYLTUMFGUBUCWUJURUWOIZVYGWUIVQFURWUIGVWSUMVOIZJZUMKIZVQWUHWUMUMGWUHVXCFVYTIZJWU
    MUYIUYKTFUDVXCVWSWUOWULVXETUMFCUEZUFUGUCWUNVXGGWULUMKIZJVQVWSWULUMGUDVXGVMWUQVPVXIUMGVOUHZUFUGUG
    UCWUKVXKURUXCIZJVYGVMVPFURUDVXKVVEWUSVYFVXMFGURCUEZUFUGZUGUGUIUGUJUKUGVXTVYDFGVXSSUKUGVHVXTTUMBC
    USUKUGUGULVTUTZUFUPVTFVKVPJZGKLZMZJZVTWAJFVRWVCJZGKLZMZWVFONWVHNOAHZIZNOBHZIZJZWVMNOCHZIZJZEZWVK
    WVPJZJZNOWVHHIZWVKWVMWVPVAWVTNOWVGFKZIZGKIZWWAWWDWVTWWDNGWVJIZGWVLIZJZWWFGWVOIZJZEZWWEWWHJZJZGKI
    ZWVTWWCWWLGNWWCOVUGIZOWVCFKZIZJWWLVRWVCFOUDWWNWWJWWPWWKWWNOYJIZOUWOIZEWWJVNVQFOUNWWQWWGWWRWWIWWQ
    OUUDIZOUUFIZJWWGVKVMFOUDWWSWWEWWTWWFFGOAUEZFGOBUEZUFUGWWRWWTOUXCIZJWWIVMVPFOUDWWTWWFWXCWWHWXBFGO
    CUEZUFUGULUGWWPWWSWXCJWWKVKVPFOUDWWSWWEWXCWWHWXAWXDUFUGUFUGUCWWMNWWJGKIZNWWKGKIZJWVTWWJWWKGNUDWX
    EWVRWXFWVSWXENWWGGKIZNWWIGKIZEWVRWWGWWIGNUNWXGWVNWXHWVQWXGNWWEGKIZNWWFGKIZJWVNWWEWWFGNUDWXIWVKWX
    JWVMGNWVJUHZGNWVLUHZUFUGWXHWXJNWWHGKIZJWVQWWFWWHGNUDWXJWVMWXMWVPWXLGNWVOUHZUFUGULUGWXFWXIWXMJWVS
    WWEWWHGNUDWXIWVKWXMWVPWXKWXNUFUGUFUGUGUKWWAWWDWVGFGONUBUKUGUPVBVSWVDDZWVFJWVIWVFJVSWVDVCWXOWVIWV
    FWVFWXOTUYCUMTWVDHIZJZUMKLZMZWVITUMVSWVDUSWXSVDURWXRHIZVDKRZURKRZWVIURVDWXRSWYBVDURWVHHIZVDKRZUR
    KRZWVIWYAWYDURWXTWYCVDWXTVDURWXQTKIZUMKIZWYCWXQTUMURVDUBWYGVDVVBIZVDVVDIZJZWYIVDVYEIZJZEZWYHWYKJ
    ZJZWYCWYGVDVVLVYLEZVVJVYKJZJZUMKIZWYOWYFWYRUMVDWYFURUYCTKIZURWXPTKIZJWYRUYCWXPTURUDWYTWYPXUAWYQW
    YTURVUITKIZWYPUYCVUITURVUKUCXUBURUYMTKIZWYPVUIUYMTURVUJUCXUCVVSVYSEWYPUYJUYLTURUNVVSVVLVYSVYLVWF
    WUCULUGUGUGXUAURUMTWWOIZGKIZTKIZWYQWXPXUETURWVCFGTUMUBUCXUFURUYHUYKJZTKZIZWYQXUEXUGTURXUEUMXTUWF
    JZGKIZXUGXUDXUJGUMXUDUUEUXDJXUJVKVPFTUDUUEXTUXDUWFUUHUXEUFUGUCXUKUYRVUCJXUGXTUWFGUMUDUYRUYHVUCUY
    KUYTVUDUFUGUGUCXUIVWAWUAJWYQUYHUYKTURUDVWAVVJWUAVYKVWDWUBUFUGUGUGZUFUGUCWYSVDWYPUMKIZVDWYQUMKZIZ
    JWYOWYPWYQUMVDUDXUMWYMXUOWYNXUMVDVVMIZVDVYMIZEWYMVVLVYLUMVDUNXUPWYJXUQWYLXUPVDVVJUMKIZVDVVKUMKIZ
    JWYJVVJVVKUMVDUDXURWYHXUSWYIUMVDVVBUHZUMVDVVDUHZUFUGXUQXUSVDVYKUMKIZJWYLVVKVYKUMVDUDXUSWYIXVBWYK
    XVAUMVDVYEUHZUFUGULUGXUOXURXVBJWYNVVJVYKUMVDUDXURWYHXVBWYKXUTXVCUFUGUFUGUGWYOVDURWWBIZGKIZWYCXVE
    WYOXVEVDVVFVYGEZVVCVYFJZJZGKIZWYOXVDXVHGVDXVDURVUGIZURWWOIZJXVHVRWVCFURUDXVJXVFXVKXVGXVJVWQWUKEX
    VFVNVQFURUNVWQVVFWUKVYGVXNWVAULUGXVKVXJWUSJXVGVKVPFURUDVXJVVCWUSVYFVXLWUTUFUGZUFUGUCXVIVDXVFGKIZ
    VDXVGGKZIZJWYOXVFXVGGVDUDXVMWYMXVOWYNXVMVDVVGIZVDVYHIZEWYMVVFVYGGVDUNXVPWYJXVQWYLXVPVDVWGIZVDVWI
    IZJWYJVVCVVEGVDUDXVRWYHXVSWYIGVDVVBUHZGVDVVDUHZUFUGXVQXVSVDWUDIZJWYLVVEVYFGVDUDXVSWYIXWBWYKXWAGV
    DVYEUHZUFUGULUGXVOXVRXWBJWYNVVCVYFGVDUDXVRWYHXWBWYKXVTXWCUFUGUFUGUGUKWYCXVEWVGFGURVDUBUKUGUGUGUI
    UIWVIWYEURVDWVHSUKUGUGUGWVFUTUFUPVEVTVTWVEWAWVBWVEWXPUMKRZTKZRZWATUMWVDSXWFTXUGUMKLZMZWAXWFGFXWG
    HIZGKRZFKZRZXWHXWFXVNRZURKRZXWLXWFXUNRZURKRXWNXWDXWOTURURXWEIXUAUMKRXWOWXPTURUMUAXUAWYQUMXULUIUG
    UJXWOXWMURXWMXWOXVGWYQGUMUMXVNIVWHWUEJWYQVVCVYFGUMUDVWHVVJWUEVYKVWKWUFUFUGUJUKUIUGXWLXWNXWJXWMFU
    RURXWKIURXWIFKIZGKRXWMXWIFURGUAXWPXVGGXWPURGFXUHIZUMKIZFKIZXVGXWIXWRFURXUGTUMFGUBUCXWSXVKXVGXWRW
    VCFURXWRGVWRWULJZUMKIZWVCXWQXWTUMGXWQVXBWUOJXWTUYHUYKTFUDVXBVWRWUOWULVXDWUPUFUGUCXXAVXFWUQJWVCVW
    RWULUMGUDVXFVKWUQVPVXHWURUFUGUGUCXVLUGUGUIUGUJUKUGXWHXWLFGXWGSUKUGWAXWHTUMACUSUKUGUGUFUPVF $.
$}

$( q11_371: PM *11.371, Vol. I (1910) p. 163; Lean PM.q11_371 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_371 $p |- ( ( ( fiff2 ph2 ps2 ) /\ ( fiff2 ps2 ch2 ) ) -> ( fiff2 ph2 ch2 ) ) $=
    ( wfiff2 wa v.x v.y tap2 wap wb tlam tlam2 wall2 wi v.u v.v q11_31 wall df-all2 v.t
    cv-ball00 cv-bl2 cv-red0 bt-iff0 cv-bap2a cv-iff cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym
    cv-and v.i bt-and0 cv-mp qiffMp v.j df-fiff2 cv-refl cv-imp t4_22 bt-imp0 q11_11 wfimp2
    q11_32 df-fimp2 v.k ax-mp qsyl )
    ABDZBCDZEZFGFAHZIZGFBHZIZJZVPGFCHZIZJZEZGKLZMZACDZFVQGKLZMZFVTGKLZMZEZWCNVLWCNWIWCOPOAHZIZPOBHZI
    ZJZPKLZMZOWMPOCHZIZJZPKLZMZEZFGFWOHIZGFWTHIZEZGKLZMZJWIWCJFGWOWTQXBWIXGWCWPWFXAWHWPXCGKRZFKZRZWF
    FGWOSXJPOWEHIZPKRZOKZRZWFXJPTAHZIZPTBHZIZJZPKZRZTKRZXNXJGXOIZGXQIZJZGKZRZTKRYBXHYGFTTXIITXCFKIZG
    KRYGXCFTGUAYHYEGYHTGFWNOKZIZPKIZFKIZYEXCYKFTWNOPFGUBUCYLTVQFKZIZYEYKVQFTYKGPVMIZPVOIZJZPKIZVQYJY
    QPGYJFWKOKZIZFWMOKZIZJYQWKWMOFUDYTYOUUBYPOPFAUEOPFBUEZUFUGUCYRGYOPKIZGYPPKIZJVQYOYPPGUDUUDVNUUEV
    PPGVMUHPGVOUHZUFUGUGUCYNTVNFKZIZTVPFKZIZJYEVNVPFTUDUUHYCUUJYDFGTAUEZFGTBUEZUFUGZUGUGZUIUGUJYGYAT
    YAYGXSYEPGGXTIGXPPKIZGXRPKIZJYEXPXRPGUDUUOYCUUPYDPGXOUHPGXQUHZUFUGUJUKUIUGXNYBXLYAOTTXMITXKOKIZP
    KRYAXKOTPUAUURXSPUURTPOYMIZGKIZOKIZXSXKUUTOTVQFGOPUBUCUVATYIIZXSUUTWNOTUUTPGWJIZGWLIZJZGKIZWNUUS
    UVEGPUUSOUUGIZOUUIIZJUVEVNVPFOUDUVGUVCUVHUVDFGOAUEFGOBUEZUFUGUCUVFPUVCGKIZPUVDGKIZJWNUVCUVDGPUDU
    VJWKUVKWMGPWJUHGPWLUHZUFUGUGUCUVBTYSIZTUUAIZJXSWKWMOTUDUVMXPUVNXROPTAUEOPTBUEZUFUGUGUGUIUGUJUKUG
    WFXNOPWESUKUGUGXAXDGKRZFKZRZWHFGWTSUVRPOWGHIZPKRZOKZRZWHUVRXRPTCHZIZJZPKZRZTKRZUWBUVRYDGUWCIZJZG
    KZRZTKRUWHUVPUWLFTTUVQITXDFKIZGKRUWLXDFTGUAUWMUWJGUWMTGFWSOKZIZPKIZFKIZUWJXDUWPFTWSOPFGUBUCUWQTV
    TFKZIZUWJUWPVTFTUWPGYPPVRIZJZPKIZVTUWOUXAPGUWOUUBFWROKZIZJUXAWMWROFUDUUBYPUXDUWTUUCOPFCUEUFUGUCU
    XBUUEGUWTPKIZJVTYPUWTPGUDUUEVPUXEVSUUFPGVRUHUFUGUGUCUWSUUJTVSFKZIZJUWJVPVSFTUDUUJYDUXGUWIUULFGTC
    UEZUFUGZUGUGZUIUGUJUWLUWGTUWGUWLUWEUWJPGGUWFIUUPGUWDPKIZJUWJXRUWDPGUDUUPYDUXKUWIUUQPGUWCUHUFUGUJ
    UKUIUGUWBUWHUVTUWGOTTUWAITUVSOKIZPKRUWGUVSOTPUAUXLUWEPUXLTPOUWRIZGKIZOKIZUWEUVSUXNOTVTFGOPUBUCUX
    OTUWNIZUWEUXNWSOTUXNPUVDGWQIZJZGKIZWSUXMUXRGPUXMUVHOUXFIZJUXRVPVSFOUDUVHUVDUXTUXQUVIFGOCUEUFUGUC
    UXSUVKPUXQGKIZJWSUVDUXQGPUDUVKWMUYAWRUVLGPWQUHUFUGUGUCUXPUVNTUXCIZJUWEWMWROTUDUVNXRUYBUWDUVOOPTC
    UEUFUGUGUGUIUGUJUKUGWHUWBOPWGSUKUGUGULXGUMTXFHIZUMKRZTKRZWCTUMXFSUYEUMTWBHIZUMKRZTKRZWCUYDUYGTUY
    CUYFUMUYCUMTXEFKIZGKIZUYFXEFGTUMUBUYJUMXOIZUMXQIZJZUYLUMUWCIZJZEZUYFUYJUMYEUWJEZGKIZUYPUYIUYQGUM
    UYIYHUWMEUYQXCXDFTUNYHYEUWMUWJUUNUXJULUGUCUYRUMYFIZUMUWKIZEUYPYEUWJGUMUNUYSUYMUYTUYOUYSUMYCGKIZU
    MYDGKIZJUYMYCYDGUMUDVUAUYKVUBUYLGUMXOUHZGUMXQUHZUFUGZUYTVUBUMUWIGKIZJUYOYDUWIGUMUDVUBUYLVUFUYNVU
    DGUMUWCUHZUFUGZULUGZUGUYPUMTWAFKZIZGKIZUYFVULUYPVULUYRUYPVUKUYQGUMVUKYNUWSEUYQVQVTFTUNYNYEUWSUWJ
    UUMUXIULUGUCVUIUGZUKUYFVULWAFGTUMUBZUKUGUGUGUIUIWCUYHTUMWBSUKUGUGUFUOUPWIVLWCWCWFVJWHVKWFUMTWEHI
    ZUMKRZTKZRZVJTUMWESVURTUYMUMKLZMZVJVURGFVUSHIZGKRZFKZRZVUTVURGUQAHZIZGUQBHZIZJZGKZRZUQKRZVVDVURU
    MVVEIZUMVVGIZJZUMKZRZUQKRVVLVUPVVQTUQUQVUQIUQVUOTKIZUMKRVVQVUOTUQUMUAVVRVVOUMVVRUQUMYNGKIZTKIZVV
    OVUOVVSTUQVQFGTUMUBUCVVTUQUYMTKZIZVVOVVSUYMTUQVVSUYSUYMYNYEGUMUUMUCVUEUGUCVWBUQUYKTKZIZUQUYLTKZI
    ZJVVOUYKUYLTUQUDVWDVVMVWFVVNTUMUQAUEZTUMUQBUEZUFUGZUGUGUIUGUJVVQVVKUQVVKVVQVVIVVOGUMUMVVJIUMVVFG
    KZIZUMVVHGKZIZJVVOVVFVVHGUMUDVWKVVMVWMVVNGUMVVEUHZGUMVVGUHZUFUGUJUKUIUGVVDVVLVVBVVKFUQUQVVCIUQVV
    AFKIZGKRVVKVVAFUQGUAVWPVVIGVWPUQGFVWAIZUMKIZFKIZVVIVVAVWRFUQUYMTUMFGUBUCVWSUQYMIZVVIVWRVQFUQVWRG
    UMVMIZUMVOIZJZUMKIZVQVWQVXCUMGVWQFVWCIZFVWEIZJVXCUYKUYLTFUDVXEVXAVXFVXBTUMFAUEZTUMFBUEZUFUGUCVXD
    GVXAUMKIZGVXBUMKIZJVQVXAVXBUMGUDVXIVNVXJVPUMGVMUHZUMGVOUHZUFUGUGUCVWTUQUUGIZUQUUIIZJVVIVNVPFUQUD
    VXMVVFVXNVVHFGUQAUEZFGUQBUEZUFUGZUGUGUIUGUJUKUGVUTVVDFGVUSSUKUGVJVUTTUMABURUKUGUGWHUMTWGHIZUMKRZ
    TKZRZVKTUMWGSVYATUYOUMKLZMZVKVYAGFVYBHIZGKRZFKZRZVYCVYAVVHGUQCHZIZJZGKZRZUQKRZVYGVYAVVNUMVYHIZJZ
    UMKZRZUQKRVYMVXSVYQTUQUQVXTIUQVXRTKIZUMKRVYQVXRTUQUMUAVYRVYOUMVYRUQUMUWSGKIZTKIZVYOVXRVYSTUQVTFG
    TUMUBUCVYTUQUYOTKZIZVYOVYSUYOTUQVYSUYTUYOUWSUWJGUMUXIUCVUHUGUCWUBVWFUQUYNTKZIZJVYOUYLUYNTUQUDVWF
    VVNWUDVYNVWHTUMUQCUEZUFUGZUGUGUIUGUJVYQVYLUQVYLVYQVYJVYOGUMUMVYKIVWMUMVYIGKZIZJVYOVVHVYIGUMUDVWM
    VVNWUHVYNVWOGUMVYHUHZUFUGUJUKUIUGVYGVYMVYEVYLFUQUQVYFIUQVYDFKIZGKRVYLVYDFUQGUAWUJVYJGWUJUQGFWUAI
    ZUMKIZFKIZVYJVYDWULFUQUYOTUMFGUBUCWUMUQUWRIZVYJWULVTFUQWULGVXBUMVRIZJZUMKIZVTWUKWUPUMGWUKVXFFWUC
    IZJWUPUYLUYNTFUDVXFVXBWURWUOVXHTUMFCUEZUFUGUCWUQVXJGWUOUMKIZJVTVXBWUOUMGUDVXJVPWUTVSVXLUMGVRUHZU
    FUGUGUCWUNVXNUQUXFIZJVYJVPVSFUQUDVXNVVHWVBVYIVXPFGUQCUEZUFUGZUGUGUIUGUJUKUGVYCVYGFGVYBSUKUGVKVYC
    TUMBCURUKUGUGULWCUSZUTUOWCFVNVSJZGKLZMZNZWCWDNFWAWVFNZGKLZMZWVIPOWVKOPAHZIZOPBHZIZJZWVPOPCHZIZJZ
    EZWVNWVSJZNZOPWVKHIZWVNWVPWVSVAWWCOPWVJFKZIZGKIZWWDWWGWWCWWGOGWVMIZGWVOIZJZWWIGWVRIZJZEZWWHWWKJZ
    NZGKIZWWCWWFWWOGOWWFPVUJIZPWVFFKZIZNWWOWAWVFFPVBWWQWWMWWSWWNWWQPYMIZPUWRIZEWWMVQVTFPUNWWTWWJWXAW
    WLWWTPUUGIZPUUIIZJWWJVNVPFPUDWXBWWHWXCWWIFGPAUEZFGPBUEZUFUGWXAWXCPUXFIZJWWLVPVSFPUDWXCWWIWXFWWKW
    XEFGPCUEZUFUGULUGWWSWXBWXFJWWNVNVSFPUDWXBWWHWXFWWKWXDWXGUFUGUTUGUCWWPOWWMGKIZOWWNGKIZNWWCWWMWWNG
    OVBWXHWWAWXIWWBWXHOWWJGKIZOWWLGKIZEWWAWWJWWLGOUNWXJWVQWXKWVTWXJOWWHGKIZOWWIGKIZJWVQWWHWWIGOUDWXL
    WVNWXMWVPGOWVMUHZGOWVOUHZUFUGWXKWXMOWWKGKIZJWVTWWIWWKGOUDWXMWVPWXPWVSWXOGOWVRUHZUFUGULUGWXIWXLWX
    PJWWBWWHWWKGOUDWXLWVNWXPWVSWXNWXQUFUGUTUGUGUKWWDWWGWVJFGPOUBUKUGUOVCWBWVGVDZWVINWVLWVINWBWVGVEWX
    RWVLWVIWVIWXRTUYFUMTWVGHIZNZUMKLZMZWVLTUMWBWVGVFWYBVGUQWYAHIZVGKRZUQKRZWVLUQVGWYASWYEVGUQWVKHIZV
    GKRZUQKRZWVLWYDWYGUQWYCWYFVGWYCVGUQWXTTKIZUMKIZWYFWXTTUMUQVGUBWYJVGVVEIZVGVVGIZJZWYLVGVYHIZJZEZW
    YKWYNJZNZWYFWYJVGVVOVYOEZVVMVYNJZNZUMKIZWYRWYIXUAUMVGWYIUQUYFTKIZUQWXSTKIZNXUAUYFWXSTUQVBXUCWYSX
    UDWYTXUCUQVULTKIZWYSUYFVULTUQVUNUCXUEUQUYPTKIZWYSVULUYPTUQVUMUCXUFVWBWUBEWYSUYMUYOTUQUNVWBVVOWUB
    VYOVWIWUFULUGUGUGXUDUQUMTWWRIZGKIZTKIZWYTWXSXUHTUQWVFFGTUMUBUCXUIUQUYKUYNJZTKZIZWYTXUHXUJTUQXUHU
    MYCUWIJZGKIZXUJXUGXUMGUMXUGUUHUXGJXUMVNVSFTUDUUHYCUXGUWIUUKUXHUFUGUCXUNVUAVUFJXUJYCUWIGUMUDVUAUY
    KVUFUYNVUCVUGUFUGUGUCXULVWDWUDJWYTUYKUYNTUQUDVWDVVMWUDVYNVWGWUEUFUGUGUGZUTUGUCXUBVGWYSUMKIZVGWYT
    UMKZIZNWYRWYSWYTUMVGVBXUPWYPXURWYQXUPVGVVPIZVGVYPIZEWYPVVOVYOUMVGUNXUSWYMXUTWYOXUSVGVVMUMKIZVGVV
    NUMKIZJWYMVVMVVNUMVGUDXVAWYKXVBWYLUMVGVVEUHZUMVGVVGUHZUFUGXUTXVBVGVYNUMKIZJWYOVVNVYNUMVGUDXVBWYL
    XVEWYNXVDUMVGVYHUHZUFUGULUGXURXVAXVEJWYQVVMVYNUMVGUDXVAWYKXVEWYNXVCXVFUFUGUTUGUGWYRVGUQWWEIZGKIZ
    WYFXVHWYRXVHVGVVIVYJEZVVFVYIJZNZGKIZWYRXVGXVKGVGXVGUQVUJIZUQWWRIZNXVKWAWVFFUQVBXVMXVIXVNXVJXVMVW
    TWUNEXVIVQVTFUQUNVWTVVIWUNVYJVXQWVDULUGXVNVXMWVBJXVJVNVSFUQUDVXMVVFWVBVYIVXOWVCUFUGZUTUGUCXVLVGX
    VIGKIZVGXVJGKZIZNWYRXVIXVJGVGVBXVPWYPXVRWYQXVPVGVVJIZVGVYKIZEWYPVVIVYJGVGUNXVSWYMXVTWYOXVSVGVWJI
    ZVGVWLIZJWYMVVFVVHGVGUDXWAWYKXWBWYLGVGVVEUHZGVGVVGUHZUFUGXVTXWBVGWUGIZJWYOVVHVYIGVGUDXWBWYLXWEWY
    NXWDGVGVYHUHZUFUGULUGXVRXWAXWEJWYQVVFVYIGVGUDXWAWYKXWEWYNXWCXWFUFUGUTUGUGUKWYFXVHWVJFGUQVGUBUKUG
    UGUGUIUIWVLWYHUQVGWVKSUKUGUGUGWVIUSUTUOVHWCWCWVHWDWVEWVHWXSUMKRZTKZRZWDTUMWVGSXWITXUJUMKLZMZWDXW
    IGFXWJHIZGKRZFKZRZXWKXWIXVQRZUQKRZXWOXWIXUQRZUQKRXWQXWGXWRTUQUQXWHIXUDUMKRXWRWXSTUQUMUAXUDWYTUMX
    UOUIUGUJXWRXWPUQXWPXWRXVJWYTGUMUMXVQIVWKWUHJWYTVVFVYIGUMUDVWKVVMWUHVYNVWNWUIUFUGUJUKUIUGXWOXWQXW
    MXWPFUQUQXWNIUQXWLFKIZGKRXWPXWLFUQGUAXWSXVJGXWSUQGFXUKIZUMKIZFKIZXVJXWLXXAFUQXUJTUMFGUBUCXXBXVNX
    VJXXAWVFFUQXXAGVXAWUOJZUMKIZWVFXWTXXCUMGXWTVXEWURJXXCUYKUYNTFUDVXEVXAWURWUOVXGWUSUFUGUCXXDVXIWUT
    JWVFVXAWUOUMGUDVXIVNWUTVSVXKWVAUFUGUGUCXVOUGUGUIUGUJUKUGXWKXWOFGXWJSUKUGWDXWKTUMACURUKUGUGUTUOVI $.
$}

$( q11_38: PM *11.38, Vol. I (1910) p. 163; Lean PM.q11_38 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_38 $p |- ( ( fimp2 ph2 ps2 ) -> ( fimp2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ( \ x . ( \ y . ( ( ( ps2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ) ) $=
    ( tap2 wap wi wa tlam tlam2 wall2 wfimp2 v.v v.u t3_45 bt-imp0 cv-bap2a cv-imp cv-trans
    bt-and0 cv-and cv-red0 cv-bap0 cv-sym cv-bl2 cv-mp q11_11 q11_32 v.t v.i df-fimp2 v.k v.j
    wall df-all2 cv-all0 cv-ball00 cv-cbv0 ax-mp )
    ABACFGZBADFGZHZVABAEFGZIZVBVDIZHZHZBJKZLZCDMZAVEBJKZAVFBJKZMZHZNOVIONCFZGZONDFZGZHZVQONEFZGZIZVS
    WBIZHZHZONVIFGZVQVSWBPWFONVHAJZGZBJGZWGWJWFWJOBVPGZBVRGZHZWKBWAGZIZWLWNIZHZHZBJGZWFWIWRBOWINVCAJ
    ZGZNVGAJZGZHWRVCVGANQXAWMXCWQXANVAAJZGZNVBAJZGZHWMVAVBANQXEWKXGWLABNCRZABNDRZSTXCNVEAJZGZNVFAJZG
    ZHWQVEVFANQXKWOXMWPXKXENVDAJZGZIWOVAVDANUAXEWKXOWNXHABNERZUBTXMXGXOIWPVBVDANUAXGWLXOWNXIXPUBTSTS
    TUCWSOWMBJGZOWQBJGZHWFWMWQBOQXQVTXRWEXQOWKBJGZOWLBJGZHVTWKWLBOQXSVQXTVSBOVPUDZBOVRUDZSTXROWOBJGZ
    OWPBJGZHWEWOWPBOQYCWCYDWDYCXSOWNBJGZIWCWKWNBOUAXSVQYEWBYABOWAUDZUBTYDXTYEIWDWLWNBOUAXTVSYEWBYBYF
    UBTSTSTTUEWGWJVHABNOUFUETUGUHAVCBJKZAVGBJKZMZYGLZYHLZHZHVJVOHYGYHUIYIVJYLVOYIUJUKUJYGFGZUKUJYHFG
    ZHZUKJKZLZVJUJUKYGYHULYQUMUNYPFGZUMJUOZUNJUOZVJUNUMYPUPYTUMUNVIFGZUMJUOZUNJUOZVJYSUUBUNYRUUAUMYR
    UMUNYOUJJGZUKJGZUUAYOUJUKUNUMUFUUEUMUNCFZGZUMUNDFZGZHZUUGUMUNEFZGZIZUUIUULIZHZHZUUAUUEUMUKUUFGZU
    KUUHGZHZUUQUKUUKGZIZUURUUTIZHZHZUKJGZUUPUUDUVDUKUMUUDUNYMUJJGZUNYNUJJGZHUVDYMYNUJUNQUVFUUSUVGUVC
    UVFUNUKUJWTGZBJGZUJJGZUUSYMUVIUJUNVCABUJUKUFUCUVJUNUKUJCFZGZUKUJDFZGZHZUJJGZUUSUVIUVOUJUNUVIUKBU
    VKGZBUVMGZHZBJGZUVOUVHUVSBUKUVHUJXDGZUJXFGZHUVSVAVBAUJQUWAUVQUWBUVRABUJCRZABUJDRZSTUCUVTUKUVQBJG
    ZUKUVRBJGZHUVOUVQUVRBUKQUWEUVLUWFUVNBUKUVKUDZBUKUVMUDZSTTUCUVPUNUVLUJJGZUNUVNUJJGZHUUSUVLUVNUJUN
    QUWIUUQUWJUURUJUKUNCRZUJUKUNDRZSTZTTZUVGUNUKUJXBGZBJGZUJJGZUVCYNUWPUJUNVGABUJUKUFUCUWQUNUVLUKUJE
    FZGZIZUVNUWSIZHZUJJGZUVCUWPUXBUJUNUWPUKUVQBUWRGZIZUVRUXDIZHZBJGZUXBUWOUXGBUKUWOUJXJGZUJXLGZHUXGV
    EVFAUJQUXIUXEUXJUXFUXIUWAUJXNGZIUXEVAVDAUJUAUWAUVQUXKUXDUWCABUJERZUBTZUXJUWBUXKIUXFVBVDAUJUAUWBU
    VRUXKUXDUWDUXLUBTZSTUCUXHUKUXEBJGZUKUXFBJGZHUXBUXEUXFBUKQUXOUWTUXPUXAUXOUWEUKUXDBJGZIUWTUVQUXDBU
    KUAUWEUVLUXQUWSUWGBUKUWRUDZUBTZUXPUWFUXQIUXAUVRUXDBUKUAUWFUVNUXQUWSUWHUXRUBTZSTTUCUXCUNUWTUJJGZU
    NUXAUJJGZHUVCUWTUXAUJUNQUYAUVAUYBUVBUYAUWIUNUWSUJJGZIUVAUVLUWSUJUNUAUWIUUQUYCUUTUWKUJUKUNERZUBTZ
    UYBUWJUYCIUVBUVNUWSUJUNUAUWJUURUYCUUTUWLUYDUBTZSTTTZSTUCUVEUMUUSUKJZGZUMUVCUKJZGZHUUPUUSUVCUKUMQ
    UYIUUJUYKUUOUYIUMUUQUKJGZUMUURUKJGZHUUJUUQUURUKUMQUYLUUGUYMUUIUKUMUUFUDZUKUMUUHUDZSTZUYKUMUVAUKJ
    GZUMUVBUKJGZHUUOUVAUVBUKUMQUYQUUMUYRUUNUYQUYLUMUUTUKJGZIUUMUUQUUTUKUMUAUYLUUGUYSUULUYNUKUMUUKUDZ
    UBTUYRUYMUYSIUUNUURUUTUKUMUAUYMUUIUYSUULUYOUYTUBTSTZSTTUUPUMUNWHGZBJGZUUAVUCUUPVUCUMBUUFGZBUUHGZ
    HZVUDBUUKGZIZVUEVUGIZHZHZBJGZUUPVUBVUKBUMVUBUNWTGZUNXBGZHVUKVCVGAUNQVUMVUFVUNVUJVUMUNXDGZUNXFGZH
    VUFVAVBAUNQVUOVUDVUPVUEABUNCRZABUNDRZSTVUNUNXJGZUNXLGZHVUJVEVFAUNQVUSVUHVUTVUIVUSVUOUNXNGZIVUHVA
    VDAUNUAVUOVUDVVAVUGVUQABUNERZUBTVUTVUPVVAIVUIVBVDAUNUAVUPVUEVVAVUGVURVVBUBTSTSTUCVULUMVUFBJGZUMV
    UJBJGZHUUPVUFVUJBUMQVVCUUJVVDUUOVVCUMVUDBJGZUMVUEBJGZHUUJVUDVUEBUMQVVEUUGVVFUUIBUMUUFUDZBUMUUHUD
    ZSTVVDUMVUHBJGZUMVUIBJGZHUUOVUHVUIBUMQVVIUUMVVJUUNVVIVVEUMVUGBJGZIUUMVUDVUGBUMUAVVEUUGVVKUULVVGB
    UMUUKUDZUBTVVJVVFVVKIUUNVUEVUGBUMUAVVFUUIVVKUULVVHVVLUBTSTSTTUEUUAVUCVHABUNUMUFUETTTUQUQVJUUCUNU
    MVIUPUETTTYJVKYKVNYJYMUKJUOZUJJZUOZVKUJUKYGUPVVOUJUVOUKJKZLZVKVVOUMUNVVPFGZUMJUOZUNJUOZVVQVVOUYH
    UOZUNJUOVVTVVMVWAUJUNUNVVNGUVFUKJUOVWAYMUJUNUKURUVFUUSUKUWNUQTUSVWAVVSUNVWAUUJUMJUOVVSUUSUUJUKUM
    UYPUSUUJVVRUMUUJUMUVPUKJGZVVRVWBUUJVWBUYIUUJUVPUUSUKUMUWMUCUYPTUEVVRVWBUVOUJUKUNUMUFUETUQTUQTVVQ
    VVTUNUMVVPUPUETVKVVQUJUKCDULUETTYKYNUKJUOZUJJZUOZVNUJUKYHUPVWEUJUKUJVLFGZUKUJVMFGZHZUKJKZLZVNVWE
    UMUNVWIFGZUMJUOZUNJUOZVWJVWEUYJUOZUNJUOVWMVWCVWNUJUNUNVWDGUVGUKJUOVWNYNUJUNUKURUVGUVCUKUYGUQTUSV
    WNVWLUNVWNUUOUMJUOVWLUVCUUOUKUMVUAUSUUOVWKUMUUOUMUNVWHUJJGZUKJGZVWKVWPUUOVWPUYKUUOVWOUVCUKUMVWOU
    NVWFUJJGZUNVWGUJJGZHUVCVWFVWGUJUNQVWQUVAVWRUVBVWQUNUKUXIBJGZUJJGZUVAVWFVWSUJUNVEABUJUKUFUCVWTUYA
    UVAVWSUWTUJUNVWSUXOUWTUXIUXEBUKUXMUCUXSTUCUYETTVWRUNUKUXJBJGZUJJGZUVBVWGVXAUJUNVFABUJUKUFUCVXBUY
    BUVBVXAUXAUJUNVXAUXPUXAUXJUXFBUKUXNUCUXTTUCUYFTTSTUCVUATUEVWKVWPVWHUJUKUNUMUFUETUQTUQTVWJVWMUNUM
    VWIUPUETVNVWJUJUKVLVMULUETTSSUGUT $.
$}

$( q11_39: PM *11.39, Vol. I (1910) p. 163; Lean PM.q11_39 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i th2 $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j th2 $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k th2 $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t th2 $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d th2 u $.
  $d th2 v $.
  $d th2 x $.
  $d th2 y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_39 $p |- ( ( ( fimp2 ph2 ps2 ) /\ ( fimp2 ch2 th2 ) ) -> ( fimp2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ( \ x . ( \ y . ( ( ( ps2 x ) y ) /\ ( ( th2 x ) y ) ) ) ) ) ) $=
    ( wfimp2 wa tap2 wap wi tlam tlam2 wall2 v.u v.v wb q11_31 v.i v.t wall df-all2 v.j
    cv-ball00 cv-bl2 cv-red0 bt-imp0 cv-bap2a cv-imp cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym
    df-fimp2 cv-and bt-and0 cv-iff cv-mp qiffMp t3_47 q11_11 q11_32 v.k cv-refl ax-mp qsyl )
    CDGZEFGZHZABACIZJZBADIZJZKZBAEIZJZBAFIZJZKZHZBLMZNZAVLVQHZBLMZAVNVSHZBLMZGZVJWCOPOCIZJZPODIZJZKZ
    PLMZNZOPOEIZJZPOFIZJZKZPLMZNZHZABAWNIJZBAXAIJZHZBLMZNZQVJWCQABWNXARXCVJXHWCWOVHXBVIWOSTWNIJZSLUA
    ZTLZUAZVHTSWNUBXLTSTCIZJZSTDIZJZKZSLMZNZVHXLPOXRIJZPLUAZOLZUAZXSXLPUCCIZJZPUCDIZJZKZPLZUAZUCLUAZ
    YCXLSYDJZSYFJZKZSLZUAZUCLUAYKXJYPTUCUCXKJUCXITLJZSLUAYPXITUCSUDYQYNSYQUCSTWMOLZJZPLJZTLJZYNXIYTT
    UCWMOPTSUEUFUUAUCXQTLZJZYNYTXQTUCYTSPXMJZPXOJZKZPLJZXQYSUUFPSYSTWJOLZJZTWLOLZJZKUUFWJWLOTUGUUIUU
    DUUKUUEOPTCUHOPTDUHUIUJUFUUGSUUDPLJZSUUEPLJZKXQUUDUUEPSUGUULXNUUMXPPSXMUKPSXOUKUIUJUJUFUUCUCXNTL
    ZJZUCXPTLZJZKYNXNXPTUCUGUUOYLUUQYMTSUCCUHZTSUCDUHZUIUJZUJUJULUJUMYPYJUCYJYPYHYNPSSYIJSYEPLJZSYGP
    LJZKYNYEYGPSUGUVAYLUVBYMPSYDUKPSYFUKUIUJUMUNULUJYCYKYAYJOUCUCYBJUCXTOLJZPLUAYJXTOUCPUDUVCYHPUVCU
    CPOUUBJZSLJZOLJZYHXTUVEOUCXQTSOPUEUFUVFUCYRJZYHUVEWMOUCUVEPSWIJZSWKJZKZSLJZWMUVDUVJSPUVDOUUNJZOU
    UPJZKUVJXNXPTOUGUVLUVHUVMUVITSOCUHTSODUHUIUJUFUVKPUVHSLJZPUVISLJZKWMUVHUVISPUGUVNWJUVOWLSPWIUKSP
    WKUKUIUJUJUFUVGUCUUHJZUCUUJJZKYHWJWLOUCUGUVPYEUVQYGOPUCCUHOPUCDUHUIUJUJUJULUJUMUNUJXSYCOPXRUBUNU
    JVHXSTSCDUOUNUJUJXBSTXAIJZSLUAZTLZUAZVITSXAUBUWATSTEIZJZSTFIZJZKZSLMZNZVIUWAPOUWGIJZPLUAZOLZUAZU
    WHUWAPUCEIZJZPUCFIZJZKZPLZUAZUCLUAZUWLUWASUWMJZSUWOJZKZSLZUAZUCLUAUWTUVSUXETUCUCUVTJUCUVRTLJZSLU
    AUXEUVRTUCSUDUXFUXCSUXFUCSTWTOLZJZPLJZTLJZUXCUVRUXITUCWTOPTSUEUFUXJUCUWFTLZJZUXCUXIUWFTUCUXISPUW
    BJZPUWDJZKZPLJZUWFUXHUXOPSUXHTWQOLZJZTWSOLZJZKUXOWQWSOTUGUXRUXMUXTUXNOPTEUHOPTFUHUIUJUFUXPSUXMPL
    JZSUXNPLJZKUWFUXMUXNPSUGUYAUWCUYBUWEPSUWBUKPSUWDUKUIUJUJUFUXLUCUWCTLZJZUCUWETLZJZKUXCUWCUWETUCUG
    UYDUXAUYFUXBTSUCEUHZTSUCFUHZUIUJZUJUJULUJUMUXEUWSUCUWSUXEUWQUXCPSSUWRJSUWNPLJZSUWPPLJZKUXCUWNUWP
    PSUGUYJUXAUYKUXBPSUWMUKPSUWOUKUIUJUMUNULUJUWLUWTUWJUWSOUCUCUWKJUCUWIOLJZPLUAUWSUWIOUCPUDUYLUWQPU
    YLUCPOUXKJZSLJZOLJZUWQUWIUYNOUCUWFTSOPUEUFUYOUCUXGJZUWQUYNWTOUCUYNPSWPJZSWRJZKZSLJZWTUYMUYSSPUYM
    OUYCJZOUYEJZKUYSUWCUWETOUGVUAUYQVUBUYRTSOEUHTSOFUHUIUJUFUYTPUYQSLJZPUYRSLJZKWTUYQUYRSPUGVUCWQVUD
    WSSPWPUKSPWRUKUIUJUJUFUYPUCUXQJZUCUXSJZKUWQWQWSOUCUGVUEUWNVUFUWPOPUCEUHOPUCFUHUIUJUJUJULUJUMUNUJ
    UWHUWLOPUWGUBUNUJVIUWHTSEFUOUNUJUJUPXHSTXGIJZSLUAZTLUAZWCTSXGUBVUISTWBIJZSLUAZTLUAZWCVUHVUKTVUGV
    UJSVUGSTXFALJZBLJZVUJXFABTSUEVUNXQUWFHZVUJVUNSBXMJZBXOJZKZBUWBJZBUWDJZKZHZBLJZVUOVUMVVBBSVUMTXDA
    LJZTXEALJZHVVBXDXEATUQVVDVURVVEVVAVVDTBAYRJZPLJZALJZVURXDVVGATWMOPABUEUFVVHTVOALZJZVURVVGVOATVVG
    BPVKJZPVMJZKZPLJZVOVVFVVMPBVVFAUUHJZAUUJJZKVVMWJWLOAUGVVOVVKVVPVVLOPACUHOPADUHUIUJUFVVNBVVKPLJZB
    VVLPLJZKVOVVKVVLPBUGVVQVLVVRVNPBVKUKPBVMUKUIUJUJUFVVJTVLALZJZTVNALZJZKVURVLVNATUGVVTVUPVWBVUQABT
    CUHZABTDUHZUIUJZUJUJVVETBAUXGJZPLJZALJZVVAXEVWGATWTOPABUEUFVWHTVTALZJZVVAVWGVTATVWGBPVPJZPVRJZKZ
    PLJZVTVWFVWMPBVWFAUXQJZAUXSJZKVWMWQWSOAUGVWOVWKVWPVWLOPAEUHOPAFUHUIUJUFVWNBVWKPLJZBVWLPLJZKVTVWK
    VWLPBUGVWQVQVWRVSPBVPUKPBVRUKUIUJUJUFVWJTVQALZJZTVSALZJZKVVAVQVSATUGVWTVUSVXBVUTABTEUHZABTFUHZUI
    UJZUJUJUPUJUFVVCSVURBLJZSVVABLJZHVUOVURVVABSUQVXFXQVXGUWFVXFSVUPBLJZSVUQBLJZKXQVUPVUQBSUGVXHXNVX
    IXPBSXMUKZBSXOUKZUIUJVXGSVUSBLJZSVUTBLJZKUWFVUSVUTBSUGVXLUWCVXMUWEBSUWBUKZBSUWDUKZUIUJUPUJZUJVUO
    STWAALZJZBLJZVUJVXSVUOVXSVVCVUOVXRVVBBSVXRVVJVWJHVVBVOVTATUQVVJVURVWJVVAVWEVXEUPUJUFVXPUJZUNVUJV
    XSWAABTSUEZUNUJUJUJULULWCVULTSWBUBUNUJUJURUSUTAWAWDWFKZKZBLMZNZWCWHKZPOVYDOPCIZJZOPDIZJZKZOPEIZJ
    ZOPFIZJZKZHZVYHVYMHZVYJVYOHZKZKZOPVYDIJZVYHVYMVYJVYOVAWUAOPVYCALZJZBLJZWUBWUEWUAWUEOBVYGJZBVYIJZ
    KZBVYLJZBVYNJZKZHZWUFWUIHZWUGWUJHZKZKZBLJZWUAWUDWUPBOWUDPVXQJZPVYBALZJZKWUPWAVYBAPUGWURWULWUTWUO
    WURPVVIJZPVWIJZHWULVOVTAPUQWVAWUHWVBWUKWVAPVVSJZPVWAJZKWUHVLVNAPUGWVCWUFWVDWUGABPCUHZABPDUHZUIUJ
    WVBPVWSJZPVXAJZKWUKVQVSAPUGWVGWUIWVHWUJABPEUHZABPFUHZUIUJUPUJWUTPWDALZJZPWFALZJZKWUOWDWFAPUGWVLW
    UMWVNWUNWVLWVCWVGHWUMVLVQAPUQWVCWUFWVGWUIWVEWVIUPUJWVNWVDWVHHWUNVNVSAPUQWVDWUGWVHWUJWVFWVJUPUJUI
    UJUIUJUFWUQOWULBLJZOWUOBLJZKWUAWULWUOBOUGWVOVYQWVPVYTWVOOWUHBLJZOWUKBLJZHVYQWUHWUKBOUQWVQVYKWVRV
    YPWVQOWUFBLJZOWUGBLJZKVYKWUFWUGBOUGWVSVYHWVTVYJBOVYGUKZBOVYIUKZUIUJWVROWUIBLJZOWUJBLJZKVYPWUIWUJ
    BOUGWWCVYMWWDVYOBOVYLUKZBOVYNUKZUIUJUPUJWVPOWUMBLJZOWUNBLJZKVYTWUMWUNBOUGWWGVYRWWHVYSWWGWVSWWCHV
    YRWUFWUIBOUQWVSVYHWWCVYMWWAWWEUPUJWWHWVTWWDHVYSWUGWUJBOUQWVTVYJWWDVYOWWBWWFUPUJUIUJUIUJUJUNWUBWU
    EVYCABPOUEUNUJUSVBWBAVYBBLMZGZWCWWINZKZKVYEVYFKWBWWIVCWWJVYEWWLVYFWWJTVUJSTWWIIJZKZSLMZNZVYETSWB
    WWIUOWWPVDUCWWOIJZVDLUAZUCLUAZVYEUCVDWWOUBWWSVDUCVYDIJZVDLUAZUCLUAZVYEWWRWXAUCWWQWWTVDWWQVDUCWWN
    TLJZSLJZWWTWWNTSUCVDUEWXDVDYDJZVDYFJZKZVDUWMJZVDUWOJZKZHZWXEWXHHZWXFWXIHZKZKZWWTWXDVDYNUXCHZYLUX
    AHZYMUXBHZKZKZSLJZWXOWXCWXTSVDWXCUCVUJTLJZUCWWMTLJZKWXTVUJWWMTUCUGWYBWXPWYCWXSWYBUCVXSTLJZWXPVUJ
    VXSTUCVYAUFWYDUCVUOTLJZWXPVXSVUOTUCVXTUFWYEUUCUXLHWXPXQUWFTUCUQUUCYNUXLUXCUUTUYIUPUJUJUJWYCUCSTW
    USJZBLJZTLJZWXSWWMWYGTUCVYBABTSUEUFWYHUCXNUWCHZXPUWEHZKZTLJZWXSWYGWYKTUCWYGSVUPVUSHZVUQVUTHZKZBL
    JZWYKWYFWYOBSWYFTWVKJZTWVMJZKWYOWDWFATUGWYQWYMWYRWYNWYQVVTVWTHWYMVLVQATUQVVTVUPVWTVUSVWCVXCUPUJZ
    WYRVWBVXBHWYNVNVSATUQVWBVUQVXBVUTVWDVXDUPUJZUIUJUFWYPSWYMBLJZSWYNBLJZKWYKWYMWYNBSUGXUAWYIXUBWYJX
    UAVXHVXLHWYIVUPVUSBSUQVXHXNVXLUWCVXJVXNUPUJZXUBVXIVXMHWYJVUQVUTBSUQVXIXPVXMUWEVXKVXOUPUJZUIUJUJU
    FWYLUCWYITLJZUCWYJTLJZKWXSWYIWYJTUCUGXUEWXQXUFWXRXUEUUOUYDHWXQXNUWCTUCUQUUOYLUYDUXAUURUYGUPUJZXU
    FUUQUYFHWXRXPUWETUCUQUUQYMUYFUXBUUSUYHUPUJZUIUJUJUJZUIUJUFWYAVDWXPSLJZVDWXSSLZJZKWXOWXPWXSSVDUGX
    UJWXKXULWXNXUJVDYOJZVDUXDJZHWXKYNUXCSVDUQXUMWXGXUNWXJXUMVDYLSLJZVDYMSLJZKWXGYLYMSVDUGXUOWXEXUPWX
    FSVDYDUKZSVDYFUKZUIUJXUNVDUXASLJZVDUXBSLJZKWXJUXAUXBSVDUGXUSWXHXUTWXISVDUWMUKZSVDUWOUKZUIUJUPUJX
    ULVDWXQSLJZVDWXRSLJZKWXNWXQWXRSVDUGXVCWXLXVDWXMXVCXUOXUSHWXLYLUXASVDUQXUOWXEXUSWXHXUQXVAUPUJXVDX
    UPXUTHWXMYMUXBSVDUQXUPWXFXUTWXIXURXVBUPUJUIUJZUIUJUJWXOVDUCWUCJZBLJZWWTXVGWXOXVGVDBYDJZBYFJZKZBU
    WMJZBUWOJZKZHZXVHXVKHZXVIXVLHZKZKZBLJZWXOXVFXVRBVDXVFUCVXQJZUCWUSJZKXVRWAVYBAUCUGXVTXVNXWAXVQXVT
    UCVVIJZUCVWIJZHXVNVOVTAUCUQXWBXVJXWCXVMXWBUCVVSJZUCVWAJZKXVJVLVNAUCUGXWDXVHXWEXVIABUCCUHZABUCDUH
    ZUIUJXWCUCVWSJZUCVXAJZKXVMVQVSAUCUGXWHXVKXWIXVLABUCEUHZABUCFUHZUIUJUPUJXWAUCWVKJZUCWVMJZKXVQWDWF
    AUCUGXWLXVOXWMXVPXWLXWDXWHHXVOVLVQAUCUQXWDXVHXWHXVKXWFXWJUPUJXWMXWEXWIHXVPVNVSAUCUQXWEXVIXWIXVLX
    WGXWKUPUJUIUJUIUJUFXVSVDXVNBLJZVDXVQBLJZKWXOXVNXVQBVDUGXWNWXKXWOWXNXWNVDXVJBLJZVDXVMBLJZHWXKXVJX
    VMBVDUQXWPWXGXWQWXJXWPVDXVHBLJZVDXVIBLJZKWXGXVHXVIBVDUGXWRWXEXWSWXFBVDYDUKZBVDYFUKZUIUJXWQVDXVKB
    LJZVDXVLBLJZKWXJXVKXVLBVDUGXXBWXHXXCWXIBVDUWMUKZBVDUWOUKZUIUJUPUJXWOVDXVOBLJZVDXVPBLJZKWXNXVOXVP
    BVDUGXXFWXLXXGWXMXXFXWRXXBHWXLXVHXVKBVDUQXWRWXEXXBWXHXWTXXDUPUJXXGXWSXXCHWXMXVIXVLBVDUQXWSWXFXXC
    WXIXXAXXEUPUJUIUJUIUJUJUNWWTXVGVYCABUCVDUEUNUJUJUJULULVYEWXBUCVDVYDUBUNUJUJUJWCWCWWKWHWCVEWWKWWM
    SLUAZTLZUAZWHTSWWIUBXXJTSTWEIJZSTWGIJZKZSLMZNZWHXXJVDUCXXNIJZVDLUAZUCLUAZXXOXXJXUKUAZUCLUAXXRXXH
    XXSTUCUCXXIJWYCSLUAXXSWWMTUCSUDWYCWXSSXUIULUJUMXXSXXQUCXXSWXNVDLUAXXQWXSWXNSVDXVEUMWXNXXPVDWXNVD
    UCXXMTLJZSLJZXXPXYAWXNXYAXULWXNXXTWXSSVDXXTUCXXKTLJZUCXXLTLJZKWXSXXKXXLTUCUGXYBWXQXYCWXRXYBUCSWY
    QBLJZTLJZWXQXXKXYDTUCWDABTSUEUFXYEXUEWXQXYDWYITUCXYDXUAWYIWYQWYMBSWYSUFXUCUJUFXUGUJUJXYCUCSWYRBL
    JZTLJZWXRXXLXYFTUCWFABTSUEUFXYGXUFWXRXYFWYJTUCXYFXUBWYJWYRWYNBSWYTUFXUDUJUFXUHUJUJUIUJUFXVEUJUNX
    XPXYAXXMTSUCVDUEUNUJULUJULUJXXOXXRUCVDXXNUBUNUJWHXXOTSWEWGUOUNUJUJUIUIUSVFVG $.
$}

$( q11_391: PM *11.391, Vol. I (1910) p. 163; Lean PM.q11_391 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 m $.
  $d ch2 n $.
  $d ch2 o $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i m $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j o $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k m $.
  $d k n $.
  $d k o $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d m n $.
  $d m o $.
  $d m ph2 $.
  $d m ps2 $.
  $d m t $.
  $d m u $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d n o $.
  $d n ph2 $.
  $d n ps2 $.
  $d n u $.
  $d n v $.
  $d n x $.
  $d n y $.
  $d o ph2 $.
  $d o ps2 $.
  $d o u $.
  $d o v $.
  $d o x $.
  $d o y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d u v $.
  $d x y $.
  q11_391 $p |- ( ( ( fimp2 ph2 ps2 ) /\ ( fimp2 ph2 ch2 ) ) <-> ( fimp2 ph2 ( \ x . ( \ y . ( ( ( ps2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ) ) $=
    ( wfimp2 wa v.u v.v tap2 wap tlam tlam2 wb wi wall2 v.i v.t q11_31 v.k v.j wall df-all2 v.m
    cv-ball00 cv-bl2 cv-red0 bt-imp0 cv-bap2a cv-imp cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym
    df-fimp2 cv-and bt-and0 cv-iff cv-mp t4_76 bt-iff0 q11_11 wfiff2 q11_33 df-fiff2 v.n
    cv-refl ax-mp qiffTrans v.o )
    CDFZCEFZGZCHIHDJKZIHEJKZGZILMZFZNVNCABADJKZBAEJKZGZBLMZFZNVNHIHCJKZVOOZWEVPOZGZILMZPZVSQRQCJZKZR
    QDJZKZOZRLMZPZQWLRQEJZKZOZRLMZPZGZIHIWPJKZHIXAJKZGZHLMZPZNVNWJNIHWPXASXCVNXHWJWQVLXBVMWQTUAWPJKZ
    TLUBZUALZUBZVLUATWPUCXLUATUACJZKZTUADJZKZOZTLMZPZVLXLRQXRJKZRLUBZQLZUBZXSXLRUDCJZKZRUDDJZKZOZRLZ
    UBZUDLUBZYCXLTYDKZTYFKZOZTLZUBZUDLUBYKXJYPUAUDUDXKKUDXIUALKZTLUBYPXIUAUDTUEYQYNTYQUDTUAWOQLZKZRL
    KZUALKZYNXIYTUAUDWOQRUATUFUGUUAUDXQUALZKZYNYTXQUAUDYTTRXMKZRXOKZOZRLKZXQYSUUFRTYSUAWLQLZKZUAWNQL
    ZKZOUUFWLWNQUAUHUUIUUDUUKUUEQRUACUIZQRUADUIUJUKUGUUGTUUDRLKZTUUERLKZOXQUUDUUERTUHUUMXNUUNXPRTXMU
    LZRTXOULUJUKUKUGUUCUDXNUALZKZUDXPUALZKZOYNXNXPUAUDUHUUQYLUUSYMUATUDCUIZUATUDDUIZUJUKZUKUKUMUKUNY
    PYJUDYJYPYHYNRTTYIKTYERLKZTYGRLKZOYNYEYGRTUHUVCYLUVDYMRTYDULZRTYFULUJUKUNUOUMUKYCYKYAYJQUDUDYBKU
    DXTQLKZRLUBYJXTQUDRUEUVFYHRUVFUDRQUUBKZTLKZQLKZYHXTUVHQUDXQUATQRUFUGUVIUDYRKZYHUVHWOQUDUVHRTWKKZ
    TWMKZOZTLKZWOUVGUVMTRUVGQUUPKZQUURKZOUVMXNXPUAQUHUVOUVKUVPUVLUATQCUIZUATQDUIUJUKUGUVNRUVKTLKZRUV
    LTLKZOWOUVKUVLTRUHUVRWLUVSWNTRWKULZTRWMULUJUKUKUGUVJUDUUHKZUDUUJKZOYHWLWNQUDUHUWAYEUWBYGQRUDCUIZ
    QRUDDUIUJUKUKUKUMUKUNUOUKXSYCQRXRUCUOUKVLXSUATCDUPUOUKUKXBTUAXAJKZTLUBZUALZUBZVMUATXAUCUWGUAXNTU
    AEJZKZOZTLMZPZVMUWGRQUWKJKZRLUBZQLZUBZUWLUWGYERUDEJZKZOZRLZUBZUDLUBZUWPUWGYLTUWQKZOZTLZUBZUDLUBU
    XBUWEUXFUAUDUDUWFKUDUWDUALKZTLUBUXFUWDUAUDTUEUXGUXDTUXGUDTUAWTQLZKZRLKZUALKZUXDUWDUXJUAUDWTQRUAT
    UFUGUXKUDUWJUALZKZUXDUXJUWJUAUDUXJTUUDRUWHKZOZRLKZUWJUXIUXORTUXIUUIUAWSQLZKZOUXOWLWSQUAUHUUIUUDU
    XRUXNUULQRUAEUIUJUKUGUXPUUMTUXNRLKZOUWJUUDUXNRTUHUUMXNUXSUWIUUORTUWHULUJUKUKUGUXMUUQUDUWIUALZKZO
    UXDXNUWIUAUDUHUUQYLUYAUXCUUTUATUDEUIZUJUKZUKUKUMUKUNUXFUXAUDUXAUXFUWSUXDRTTUWTKUVCTUWRRLKZOUXDYE
    UWRRTUHUVCYLUYDUXCUVERTUWQULUJUKUNUOUMUKUWPUXBUWNUXAQUDUDUWOKUDUWMQLKZRLUBUXAUWMQUDRUEUYEUWSRUYE
    UDRQUXLKZTLKZQLKZUWSUWMUYGQUDUWJUATQRUFUGUYHUDUXHKZUWSUYGWTQUDUYGRUVKTWRKZOZTLKZWTUYFUYKTRUYFUVO
    QUXTKZOUYKXNUWIUAQUHUVOUVKUYMUYJUVQUATQEUIUJUKUGUYLUVRRUYJTLKZOWTUVKUYJTRUHUVRWLUYNWSUVTTRWRULUJ
    UKUKUGUYIUWAUDUXQKZOUWSWLWSQUDUHUWAYEUYOUWRUWCQRUDEUIUJUKUKUKUMUKUNUOUKUWLUWPQRUWKUCUOUKVMUWLUAT
    CEUPUOUKUKUQXHTUAXGJKZTLUBZUALUBZWJUATXGUCUYRTUAWIJKZTLUBZUALUBZWJUYQUYTUAUYPUYSTUYPTUAXFILKZHLK
    ZUYSXFIHUATUFVUCXQUWJGZUYSVUCTHXMKZHXOKZOZVUEHUWHKZOZGZHLKZVUDVUBVUJHTVUBUAXDILKZUAXEILKZGVUJXDX
    EIUAURVULVUGVUMVUIVULUAHIYRKZRLKZILKZVUGXDVUOIUAWOQRIHUFUGVUPUAHICJZKZHIDJZKZOZILKZVUGVUOVVAIUAV
    UOHRVUQKZRVUSKZOZRLKZVVAVUNVVERHVUNIUUHKZIUUJKZOVVEWLWNQIUHVVGVVCVVHVVDQRICUIZQRIDUIUJUKUGVVFHVV
    CRLKZHVVDRLKZOVVAVVCVVDRHUHVVJVURVVKVUTRHVUQULZRHVUSULUJUKUKUGVVBUAVURILKZUAVUTILKZOVUGVURVUTIUA
    UHVVMVUEVVNVUFIHUACUIZIHUADUIUJUKUKUKVUMUAHIUXHKZRLKZILKZVUIXEVVQIUAWTQRIHUFUGVVRUAVURHIEJZKZOZI
    LKZVUIVVQVWAIUAVVQHVVCRVVSKZOZRLKZVWAVVPVWDRHVVPVVGIUXQKZOVWDWLWSQIUHVVGVVCVWFVWCVVIQRIEUIUJUKUG
    VWEVVJHVWCRLKZOVWAVVCVWCRHUHVVJVURVWGVVTVVLRHVVSULUJUKUKUGVWBVVMUAVVTILKZOVUIVURVVTIUAUHVVMVUEVW
    HVUHVVOIHUAEUIUJUKUKUKUQUKUGVUKTVUGHLKZTVUIHLKZGVUDVUGVUIHTURVWIXQVWJUWJVWITVUEHLKZTVUFHLKZOXQVU
    EVUFHTUHVWKXNVWLXPHTXMULZHTXOULUJUKVWJVWKTVUHHLKZOUWJVUEVUHHTUHVWKXNVWNUWIVWMHTUWHULUJUKUQUKUKVU
    DTUAWHHLZKZILKZUYSVWQVUDVWQTIXMKZIXOKZOZVWRIUWHKZOZGZILKZVUDVWPVXCITVWPUAWFHLZKZUAWGHLZKZGVXCWFW
    GHUAURVXFVWTVXHVXBVXFUAWEHLZKZUAVOHLZKZOVWTWEVOHUAUHVXJVWRVXLVWSHIUACUIZHIUADUIZUJUKVXHVXJUAVPHL
    ZKZOVXBWEVPHUAUHVXJVWRVXPVXAVXMHIUAEUIZUJUKUQUKUGVXDTVWTILKZTVXBILKZGVUDVWTVXBITURVXRXQVXSUWJVXR
    TVWRILKZTVWSILKZOXQVWRVWSITUHVXTXNVYAXPITXMULZITXOULZUJUKVXSVXTTVXAILKZOUWJVWRVXAITUHVXTXNVYDUWI
    VYBITUWHULZUJUKUQUKUKZUOUYSVWQWHHIUATUFZUOUKUKUKUMUMWJVUAUATWIUCUOUKUKUSUTWJHWEVQOZILMZPZNZWJVSN
    HWHVYHNZILMZPZVYKRQVYMQRCJZKZQRDJZKZOZVYPQREJZKZOZGZVYPVYRWUAGZOZNZQRVYMJKZVYPVYRWUAVAWUFQRVYLHL
    ZKZILKZWUGWUJWUFWUJQIVYOKZIVYQKZOZWUKIVYTKZOZGZWUKWULWUNGZOZNZILKZWUFWUIWUSIQWUIRVWOKZRVYHHLZKZN
    WUSWHVYHHRVBWVAWUPWVCWURWVARVXEKZRVXGKZGWUPWFWGHRURWVDWUMWVEWUOWVDRVXIKZRVXKKZOWUMWEVOHRUHWVFWUK
    WVGWULHIRCUIZHIRDUIZUJUKWVEWVFRVXOKZOWUOWEVPHRUHWVFWUKWVJWUNWVHHIREUIZUJUKUQUKWVCWVFRVQHLZKZOWUR
    WEVQHRUHWVFWUKWVMWUQWVHWVMWVGWVJGWUQVOVPHRURWVGWULWVJWUNWVIWVKUQUKUJUKUSUKUGWUTQWUPILKZQWURILKZN
    WUFWUPWURIQVBWVNWUCWVOWUEWVNQWUMILKZQWUOILKZGWUCWUMWUOIQURWVPVYSWVQWUBWVPQWUKILKZQWULILKZOVYSWUK
    WULIQUHWVRVYPWVSVYRIQVYOULZIQVYQULZUJUKWVQWVRQWUNILKZOWUBWUKWUNIQUHWVRVYPWWBWUAWVTIQVYTULZUJUKUQ
    UKWVOWVRQWUQILKZOWUEWUKWUQIQUHWVRVYPWWDWUDWVTWWDWVSWWBGWUDWULWUNIQURWVSVYRWWBWUAWWAWWCUQUKUJUKUS
    UKUKUOWUGWUJVYLHIRQUFUOUKUTVCWIVYIVDZVYKOVYNVYKOWIVYIVEWWEVYNVYKVYKWWEUAUYSTUAVYIJKZNZTLMZPZVYNU
    ATWIVYIVFWWIVGUDWWHJKZVGLUBZUDLUBZVYNUDVGWWHUCWWLVGUDVYMJKZVGLUBZUDLUBZVYNWWKWWNUDWWJWWMVGWWJVGU
    DWWGUALKZTLKZWWMWWGUATUDVGUFWWQVGYDKZVGYFKZOZWWRVGUWQKZOZGZWWRWWSWXAGZOZNZWWMWWQVGYNUXDGZYLYMUXC
    GZOZNZTLKZWXFWWPWXJTVGWWPUDUYSUALKZUDWWFUALKZNWXJUYSWWFUAUDVBWXLWXGWXMWXIWXLUDVWQUALKZWXGUYSVWQU
    AUDVYGUGWXNUDVUDUALKZWXGVWQVUDUAUDVYFUGWXOUUCUXMGWXGXQUWJUAUDURUUCYNUXMUXDUVBUYCUQUKUKUKWXMUDTUA
    WVBKZILKZUALKZWXIWWFWXQUAUDVYHHIUATUFUGWXRUDXNXPUWIGZOZUALZKZWXIWXQWXTUAUDWXQTVWRVWSVXAGZOZILKZW
    XTWXPWYDITWXPVXJUAWVLKZOWYDWEVQHUAUHVXJVWRWYFWYCVXMWYFVXLVXPGWYCVOVPHUAURVXLVWSVXPVXAVXNVXQUQUKZ
    UJUKUGWYEVXTTWYCILKZOWXTVWRWYCITUHVXTXNWYHWXSVYBWYHVYAVYDGWXSVWSVXAITURVYAXPVYDUWIVYCVYEUQUKZUJU
    KUKUGWYBUUQUDWXSUALZKZOWXIXNWXSUAUDUHUUQYLWYKWXHUUTWYKUUSUYAGWXHXPUWIUAUDURUUSYMUYAUXCUVAUYBUQUK
    ZUJUKUKUKZUSUKUGWXKVGWXGTLKZVGWXITLZKZNWXFWXGWXITVGVBWYNWXCWYPWXEWYNVGYOKZVGUXEKZGWXCYNUXDTVGURW
    YQWWTWYRWXBWYQVGYLTLKZVGYMTLKZOWWTYLYMTVGUHWYSWWRWYTWWSTVGYDULZTVGYFULZUJUKWYRWYSVGUXCTLKZOWXBYL
    UXCTVGUHWYSWWRXUCWXAXUATVGUWQULZUJUKUQUKWYPWYSVGWXHTLKZOWXEYLWXHTVGUHWYSWWRXUEWXDXUAXUEWYTXUCGWX
    DYMUXCTVGURWYTWWSXUCWXAXUBXUDUQUKUJUKZUSUKUKWXFVGUDWUHKZILKZWWMXUHWXFXUHVGIYDKZIYFKZOZXUIIUWQKZO
    ZGZXUIXUJXULGZOZNZILKZWXFXUGXUQIVGXUGUDVWOKZUDWVBKZNXUQWHVYHHUDVBXUSXUNXUTXUPXUSUDVXEKZUDVXGKZGX
    UNWFWGHUDURXVAXUKXVBXUMXVAUDVXIKZUDVXKKZOXUKWEVOHUDUHXVCXUIXVDXUJHIUDCUIZHIUDDUIZUJUKXVBXVCUDVXO
    KZOXUMWEVPHUDUHXVCXUIXVGXULXVEHIUDEUIZUJUKUQUKXUTXVCUDWVLKZOXUPWEVQHUDUHXVCXUIXVIXUOXVEXVIXVDXVG
    GXUOVOVPHUDURXVDXUJXVGXULXVFXVHUQUKUJUKUSUKUGXURVGXUNILKZVGXUPILKZNWXFXUNXUPIVGVBXVJWXCXVKWXEXVJ
    VGXUKILKZVGXUMILKZGWXCXUKXUMIVGURXVLWWTXVMWXBXVLVGXUIILKZVGXUJILKZOWWTXUIXUJIVGUHXVNWWRXVOWWSIVG
    YDULZIVGYFULZUJUKXVMXVNVGXULILKZOWXBXUIXULIVGUHXVNWWRXVRWXAXVPIVGUWQULZUJUKUQUKXVKXVNVGXUOILKZOW
    XEXUIXUOIVGUHXVNWWRXVTWXDXVPXVTXVOXVRGWXDXUJXULIVGURXVOWWSXVRWXAXVQXVSUQUKUJUKUSUKUKUOWWMXUHVYLH
    IUDVGUFUOUKUKUKUMUMVYNWWOUDVGVYMUCUOUKUKUKVYKVHUJUTVIWJWJVYJVSWJVHVYJWWFTLUBZUALZUBZVSUATVYIUCXW
    CUAXNTUAVRJKZOZTLMZPZVSXWCVGUDXWFJKZVGLUBZUDLZUBZXWGXWCWYOUBZUDLUBXWKXWAXWLUAUDUDXWBKWXMTLUBXWLW
    WFUAUDTUEWXMWXITWYMUMUKUNXWLXWIUDXWLWXEVGLUBXWIWXIWXETVGXUFUNWXEXWHVGWXEVGUDXWEUALKZTLKZXWHXWNWX
    EXWNWYPWXEXWMWXITVGXWMUUQUDXWDUALKZOWXIXNXWDUAUDUHUUQYLXWOWXHUUTXWOUDTWYFILKZUALKZWXHXWDXWPUAUDV
    QHIUATUFUGXWQWYKWXHXWPWXSUAUDXWPWYHWXSWYFWYCITWYGUGWYIUKUGWYLUKUKUJUKUGXUFUKZUOXWHXWNXWEUATUDVGU
    FZUOUKUMUKUMUKXWGXWKUDVGXWFUCZUOUKVSXWGUATCVRUPZUOUKUKUSUTVJVNVNVSWDVNVHVSXWGWDXXAXWGXWKWDXWTXWK
    UDWWRVGUDWCJKZOZVGLMZPZWDXWKTUAXXDJKZTLUBZUALZUBZXXEXWKTVKCJZKZTVKDJZKZTVKEJZKZGZOZTLZUBZVKLUBZX
    XIXWKVGXXJKZVGXXLKZVGXXNKZGZOZVGLUBZVKLUBXXTXWIXYFUDVKVKXWJKVKXWHUDLKZVGLUBXYFXWHUDVKVGUEXYGXYEV
    GXYGVKXWNUDLKZXYEXWHXWNUDVKXWSUGXYHVKWXEUDLKZXYEXWNWXEUDVKXWRUGXYIVKWWRUDLZKZVKWXDUDLZKZOXYEWWRW
    XDUDVKUHXYKXYAXYMXYDUDVGVKCUIXYMVKWWSUDLZKZVKWXAUDLZKZGXYDWWSWXAUDVKURXYOXYBXYQXYCUDVGVKDUIUDVGV
    KEUIUQUKUJUKUKUKUMUKUNXYFXXSVKXXSXYFXXQXYETVGVGXXRKVGXXKTLKZVGXXPTLKZOXYEXXKXXPTVGUHXYRXYAXYSXYD
    TVGXXJULXYSVGXXMTLKZVGXXOTLKZGXYDXXMXXOTVGURXYTXYBYUAXYCTVGXXLULTVGXXNULUQUKUJUKUNUOUMUKXXIXXTXX
    GXXSUAVKVKXXHKVKXXFUALKZTLUBXXSXXFUAVKTUEYUBXXQTYUBVKTUAXXCUDLKZVGLKZUALKZXXQXXFYUDUAVKXXCUDVGUA
    TUFUGYUEVKWYAKZXXQYUDWXTUAVKYUDTVGXMKZVGXOKZVGUWHKZGZOZVGLKZWXTYUCYUKVGTYUCUAXYJKZUAXXBUDLKZOYUK
    WWRXXBUDUAUHYUMYUGYUNYUJUDVGUACUIYUNUAVGUDWBALKZBLKZUDLKZYUJXXBYUPUDUAWBABUDVGUFUGYUQUAXYLKZYUJY
    UPWXDUDUAYUPVGBYFKZBUWQKZGZBLKZWXDYUOYVABVGYUOUDVTALKZUDWAALKZGYVAVTWAAUDURYVCYUSYVDYUTABUDDUIAB
    UDEUIUQUKUGYVBVGYUSBLKZVGYUTBLKZGWXDYUSYUTBVGURYVEWWSYVFWXABVGYFULBVGUWQULUQUKUKUGYURUAXYNKZUAXY
    PKZGYUJWWSWXAUDUAURYVGYUHYVHYUIUDVGUADUIUDVGUAEUIUQUKUKUKUJUKUGYULTYUGVGLKZTYUJVGLKZOWXTYUGYUJVG
    TUHYVIXNYVJWXSVGTXMULYVJTYUHVGLKZTYUIVGLKZGWXSYUHYUIVGTURYVKXPYVLUWIVGTXOULVGTUWHULUQUKUJUKUKUGY
    UFVKUUPKZVKWYJKZOXXQXNWXSUAVKUHYVMXXKYVNXXPUATVKCUIYVNVKUURKZVKUXTKZGXXPXPUWIUAVKURYVOXXMYVPXXOU
    ATVKDUIUATVKEUIUQUKUJUKUKUKUMUKUNUOUKXXEXXIUATXXDUCUOUKWDXXEUDVGCWCUPUOUKUKUKUSUT $.
$}

$( q11_4: PM *11.4, Vol. I (1910) p. 163; Lean PM.q11_4 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i th2 $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j th2 $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k th2 $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t th2 $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d th2 u $.
  $d th2 v $.
  $d th2 x $.
  $d th2 y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_4 $p |- ( ( ( fiff2 ph2 ps2 ) /\ ( fiff2 ch2 th2 ) ) -> ( fiff2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ( \ x . ( \ y . ( ( ( ps2 x ) y ) /\ ( ( th2 x ) y ) ) ) ) ) ) $=
    ( wfiff2 wa tap2 wap wb tlam tlam2 wall2 v.u v.v q11_31 v.i v.t wall df-all2 v.j cv-ball00
    cv-bl2 cv-red0 bt-iff0 cv-bap2a cv-iff cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym df-fiff2
    cv-and bt-and0 cv-mp qiffMp wi t4_38 bt-imp0 cv-imp q11_11 wfimp2 q11_32 df-fimp2 v.k
    cv-refl ax-mp qsyl )
    CDGZEFGZHZABACIZJZBADIZJZKZBAEIZJZBAFIZJZKZHZBLMZNZAVOVTHZBLMZAVQWBHZBLMZGZVMWFOPOCIZJZPODIZJZKZ
    PLMZNZOPOEIZJZPOFIZJZKZPLMZNZHZABAWQIJZBAXDIJZHZBLMZNZKVMWFKABWQXDQXFVMXKWFWRVKXEVLWRRSWQIJZRLTZ
    SLZTZVKSRWQUAXOSRSCIZJZRSDIZJZKZRLMZNZVKXOPOYAIJZPLTZOLZTZYBXOPUBCIZJZPUBDIZJZKZPLZTZUBLTZYFXORY
    GJZRYIJZKZRLZTZUBLTYNXMYSSUBUBXNJUBXLSLJZRLTYSXLSUBRUCYTYQRYTUBRSWPOLZJZPLJZSLJZYQXLUUCSUBWPOPSR
    UDUEUUDUBXTSLZJZYQUUCXTSUBUUCRPXPJZPXRJZKZPLJZXTUUBUUIPRUUBSWMOLZJZSWOOLZJZKUUIWMWOOSUFUULUUGUUN
    UUHOPSCUGOPSDUGUHUIUEUUJRUUGPLJZRUUHPLJZKXTUUGUUHPRUFUUOXQUUPXSPRXPUJPRXRUJUHUIUIUEUUFUBXQSLZJZU
    BXSSLZJZKYQXQXSSUBUFUURYOUUTYPSRUBCUGZSRUBDUGZUHUIZUIUIUKUIULYSYMUBYMYSYKYQPRRYLJRYHPLJZRYJPLJZK
    YQYHYJPRUFUVDYOUVEYPPRYGUJPRYIUJUHUIULUMUKUIYFYNYDYMOUBUBYEJUBYCOLJZPLTYMYCOUBPUCUVFYKPUVFUBPOUU
    EJZRLJZOLJZYKYCUVHOUBXTSROPUDUEUVIUBUUAJZYKUVHWPOUBUVHPRWLJZRWNJZKZRLJZWPUVGUVMRPUVGOUUQJZOUUSJZ
    KUVMXQXSSOUFUVOUVKUVPUVLSROCUGSRODUGUHUIUEUVNPUVKRLJZPUVLRLJZKWPUVKUVLRPUFUVQWMUVRWORPWLUJRPWNUJ
    UHUIUIUEUVJUBUUKJZUBUUMJZKYKWMWOOUBUFUVSYHUVTYJOPUBCUGOPUBDUGUHUIUIUIUKUIULUMUIYBYFOPYAUAUMUIVKY
    BSRCDUNUMUIUIXERSXDIJZRLTZSLZTZVLSRXDUAUWDSRSEIZJZRSFIZJZKZRLMZNZVLUWDPOUWJIJZPLTZOLZTZUWKUWDPUB
    EIZJZPUBFIZJZKZPLZTZUBLTZUWOUWDRUWPJZRUWRJZKZRLZTZUBLTUXCUWBUXHSUBUBUWCJUBUWASLJZRLTUXHUWASUBRUC
    UXIUXFRUXIUBRSXCOLZJZPLJZSLJZUXFUWAUXLSUBXCOPSRUDUEUXMUBUWISLZJZUXFUXLUWISUBUXLRPUWEJZPUWGJZKZPL
    JZUWIUXKUXRPRUXKSWTOLZJZSXBOLZJZKUXRWTXBOSUFUYAUXPUYCUXQOPSEUGOPSFUGUHUIUEUXSRUXPPLJZRUXQPLJZKUW
    IUXPUXQPRUFUYDUWFUYEUWHPRUWEUJPRUWGUJUHUIUIUEUXOUBUWFSLZJZUBUWHSLZJZKUXFUWFUWHSUBUFUYGUXDUYIUXES
    RUBEUGZSRUBFUGZUHUIZUIUIUKUIULUXHUXBUBUXBUXHUWTUXFPRRUXAJRUWQPLJZRUWSPLJZKUXFUWQUWSPRUFUYMUXDUYN
    UXEPRUWPUJPRUWRUJUHUIULUMUKUIUWOUXCUWMUXBOUBUBUWNJUBUWLOLJZPLTUXBUWLOUBPUCUYOUWTPUYOUBPOUXNJZRLJ
    ZOLJZUWTUWLUYQOUBUWISROPUDUEUYRUBUXJJZUWTUYQXCOUBUYQPRWSJZRXAJZKZRLJZXCUYPVUBRPUYPOUYFJZOUYHJZKV
    UBUWFUWHSOUFVUDUYTVUEVUASROEUGSROFUGUHUIUEVUCPUYTRLJZPVUARLJZKXCUYTVUARPUFVUFWTVUGXBRPWSUJRPXAUJ
    UHUIUIUEUYSUBUXTJZUBUYBJZKUWTWTXBOUBUFVUHUWQVUIUWSOPUBEUGOPUBFUGUHUIUIUIUKUIULUMUIUWKUWOOPUWJUAU
    MUIVLUWKSREFUNUMUIUIUOXKRSXJIJZRLTZSLTZWFSRXJUAVULRSWEIJZRLTZSLTZWFVUKVUNSVUJVUMRVUJRSXIALJZBLJZ
    VUMXIABSRUDVUQXTUWIHZVUMVUQRBXPJZBXRJZKZBUWEJZBUWGJZKZHZBLJZVURVUPVVEBRVUPSXGALJZSXHALJZHVVEXGXH
    ASUPVVGVVAVVHVVDVVGSBAUUAJZPLJZALJZVVAXGVVJASWPOPABUDUEVVKSVRALZJZVVAVVJVRASVVJBPVNJZPVPJZKZPLJZ
    VRVVIVVPPBVVIAUUKJZAUUMJZKVVPWMWOOAUFVVRVVNVVSVVOOPACUGOPADUGUHUIUEVVQBVVNPLJZBVVOPLJZKVRVVNVVOP
    BUFVVTVOVWAVQPBVNUJPBVPUJUHUIUIUEVVMSVOALZJZSVQALZJZKVVAVOVQASUFVWCVUSVWEVUTABSCUGZABSDUGZUHUIZU
    IUIVVHSBAUXJJZPLJZALJZVVDXHVWJASXCOPABUDUEVWKSWCALZJZVVDVWJWCASVWJBPVSJZPWAJZKZPLJZWCVWIVWPPBVWI
    AUXTJZAUYBJZKVWPWTXBOAUFVWRVWNVWSVWOOPAEUGOPAFUGUHUIUEVWQBVWNPLJZBVWOPLJZKWCVWNVWOPBUFVWTVTVXAWB
    PBVSUJPBWAUJUHUIUIUEVWMSVTALZJZSWBALZJZKVVDVTWBASUFVXCVVBVXEVVCABSEUGZABSFUGZUHUIZUIUIUOUIUEVVFR
    VVABLJZRVVDBLJZHVURVVAVVDBRUPVXIXTVXJUWIVXIRVUSBLJZRVUTBLJZKXTVUSVUTBRUFVXKXQVXLXSBRXPUJZBRXRUJZ
    UHUIVXJRVVBBLJZRVVCBLJZKUWIVVBVVCBRUFVXOUWFVXPUWHBRUWEUJZBRUWGUJZUHUIUOUIZUIVURRSWDALZJZBLJZVUMV
    YBVURVYBVVFVURVYAVVEBRVYAVVMVWMHVVEVRWCASUPVVMVVAVWMVVDVWHVXHUOUIUEVXSUIZUMVUMVYBWDABSRUDZUMUIUI
    UIUKUKWFVUOSRWEUAUMUIUIUHUQURAWDWGWIKZUSZBLMZNZWFWKUSZPOVYGOPCIZJZOPDIZJZKZOPEIZJZOPFIZJZKZHZVYK
    VYPHZVYMVYRHZKZUSZOPVYGIJZVYKVYPVYMVYRUTWUDOPVYFALZJZBLJZWUEWUHWUDWUHOBVYJJZBVYLJZKZBVYOJZBVYQJZ
    KZHZWUIWULHZWUJWUMHZKZUSZBLJZWUDWUGWUSBOWUGPVXTJZPVYEALZJZUSWUSWDVYEAPVAWVAWUOWVCWURWVAPVVLJZPVW
    LJZHWUOVRWCAPUPWVDWUKWVEWUNWVDPVWBJZPVWDJZKWUKVOVQAPUFWVFWUIWVGWUJABPCUGZABPDUGZUHUIWVEPVXBJZPVX
    DJZKWUNVTWBAPUFWVJWULWVKWUMABPEUGZABPFUGZUHUIUOUIWVCPWGALZJZPWIALZJZKWURWGWIAPUFWVOWUPWVQWUQWVOW
    VFWVJHWUPVOVTAPUPWVFWUIWVJWULWVHWVLUOUIWVQWVGWVKHWUQVQWBAPUPWVGWUJWVKWUMWVIWVMUOUIUHUIVBUIUEWUTO
    WUOBLJZOWURBLJZUSWUDWUOWURBOVAWVRVYTWVSWUCWVROWUKBLJZOWUNBLJZHVYTWUKWUNBOUPWVTVYNWWAVYSWVTOWUIBL
    JZOWUJBLJZKVYNWUIWUJBOUFWWBVYKWWCVYMBOVYJUJZBOVYLUJZUHUIWWAOWULBLJZOWUMBLJZKVYSWULWUMBOUFWWFVYPW
    WGVYRBOVYOUJZBOVYQUJZUHUIUOUIWVSOWUPBLJZOWUQBLJZKWUCWUPWUQBOUFWWJWUAWWKWUBWWJWWBWWFHWUAWUIWULBOU
    PWWBVYKWWFVYPWWDWWHUOUIWWKWWCWWGHWUBWUJWUMBOUPWWCVYMWWGVYRWWEWWIUOUIUHUIVBUIUIUMWUEWUHVYFABPOUDU
    MUIUQVCWEAVYEBLMZVDZWFWWLNZUSZUSVYHVYIUSWEWWLVEWWMVYHWWOVYIWWMSVUMRSWWLIJZUSZRLMZNZVYHSRWEWWLVFW
    WSVGUBWWRIJZVGLTZUBLTZVYHUBVGWWRUAWXBVGUBVYGIJZVGLTZUBLTZVYHWXAWXDUBWWTWXCVGWWTVGUBWWQSLJZRLJZWX
    CWWQSRUBVGUDWXGVGYGJZVGYIJZKZVGUWPJZVGUWRJZKZHZWXHWXKHZWXIWXLHZKZUSZWXCWXGVGYQUXFHZYOUXDHZYPUXEH
    ZKZUSZRLJZWXRWXFWYCRVGWXFUBVUMSLJZUBWWPSLJZUSWYCVUMWWPSUBVAWYEWXSWYFWYBWYEUBVYBSLJZWXSVUMVYBSUBV
    YDUEWYGUBVURSLJZWXSVYBVURSUBVYCUEWYHUUFUXOHWXSXTUWISUBUPUUFYQUXOUXFUVCUYLUOUIUIUIWYFUBRSWVBJZBLJ
    ZSLJZWYBWWPWYJSUBVYEABSRUDUEWYKUBXQUWFHZXSUWHHZKZSLJZWYBWYJWYNSUBWYJRVUSVVBHZVUTVVCHZKZBLJZWYNWY
    IWYRBRWYISWVNJZSWVPJZKWYRWGWIASUFWYTWYPXUAWYQWYTVWCVXCHWYPVOVTASUPVWCVUSVXCVVBVWFVXFUOUIZXUAVWEV
    XEHWYQVQWBASUPVWEVUTVXEVVCVWGVXGUOUIZUHUIUEWYSRWYPBLJZRWYQBLJZKWYNWYPWYQBRUFXUDWYLXUEWYMXUDVXKVX
    OHWYLVUSVVBBRUPVXKXQVXOUWFVXMVXQUOUIZXUEVXLVXPHWYMVUTVVCBRUPVXLXSVXPUWHVXNVXRUOUIZUHUIUIUEWYOUBW
    YLSLJZUBWYMSLJZKWYBWYLWYMSUBUFXUHWXTXUIWYAXUHUURUYGHWXTXQUWFSUBUPUURYOUYGUXDUVAUYJUOUIZXUIUUTUYI
    HWYAXSUWHSUBUPUUTYPUYIUXEUVBUYKUOUIZUHUIUIUIZVBUIUEWYDVGWXSRLJZVGWYBRLZJZUSWXRWXSWYBRVGVAXUMWXNX
    UOWXQXUMVGYRJZVGUXGJZHWXNYQUXFRVGUPXUPWXJXUQWXMXUPVGYORLJZVGYPRLJZKWXJYOYPRVGUFXURWXHXUSWXIRVGYG
    UJZRVGYIUJZUHUIXUQVGUXDRLJZVGUXERLJZKWXMUXDUXERVGUFXVBWXKXVCWXLRVGUWPUJZRVGUWRUJZUHUIUOUIXUOVGWX
    TRLJZVGWYARLJZKWXQWXTWYARVGUFXVFWXOXVGWXPXVFXURXVBHWXOYOUXDRVGUPXURWXHXVBWXKXUTXVDUOUIXVGXUSXVCH
    WXPYPUXERVGUPXUSWXIXVCWXLXVAXVEUOUIUHUIZVBUIUIWXRVGUBWUFJZBLJZWXCXVJWXRXVJVGBYGJZBYIJZKZBUWPJZBU
    WRJZKZHZXVKXVNHZXVLXVOHZKZUSZBLJZWXRXVIXWABVGXVIUBVXTJZUBWVBJZUSXWAWDVYEAUBVAXWCXVQXWDXVTXWCUBVV
    LJZUBVWLJZHXVQVRWCAUBUPXWEXVMXWFXVPXWEUBVWBJZUBVWDJZKXVMVOVQAUBUFXWGXVKXWHXVLABUBCUGZABUBDUGZUHU
    IXWFUBVXBJZUBVXDJZKXVPVTWBAUBUFXWKXVNXWLXVOABUBEUGZABUBFUGZUHUIUOUIXWDUBWVNJZUBWVPJZKXVTWGWIAUBU
    FXWOXVRXWPXVSXWOXWGXWKHXVRVOVTAUBUPXWGXVKXWKXVNXWIXWMUOUIXWPXWHXWLHXVSVQWBAUBUPXWHXVLXWLXVOXWJXW
    NUOUIUHUIVBUIUEXWBVGXVQBLJZVGXVTBLJZUSWXRXVQXVTBVGVAXWQWXNXWRWXQXWQVGXVMBLJZVGXVPBLJZHWXNXVMXVPB
    VGUPXWSWXJXWTWXMXWSVGXVKBLJZVGXVLBLJZKWXJXVKXVLBVGUFXXAWXHXXBWXIBVGYGUJZBVGYIUJZUHUIXWTVGXVNBLJZ
    VGXVOBLJZKWXMXVNXVOBVGUFXXEWXKXXFWXLBVGUWPUJZBVGUWRUJZUHUIUOUIXWRVGXVRBLJZVGXVSBLJZKWXQXVRXVSBVG
    UFXXIWXOXXJWXPXXIXXAXXEHWXOXVKXVNBVGUPXXAWXHXXEWXKXXCXXGUOUIXXJXXBXXFHWXPXVLXVOBVGUPXXBWXIXXFWXL
    XXDXXHUOUIUHUIVBUIUIUMWXCXVJVYFABUBVGUDUMUIUIUIUKUKVYHWXEUBVGVYGUAUMUIUIUIWFWFWWNWKWFVHWWNWWPRLT
    ZSLZTZWKSRWWLUAXXMSRSWHIJZRSWJIJZKZRLMZNZWKXXMVGUBXXQIJZVGLTZUBLTZXXRXXMXUNTZUBLTXYAXXKXYBSUBUBX
    XLJWYFRLTXYBWWPSUBRUCWYFWYBRXULUKUIULXYBXXTUBXYBWXQVGLTXXTWYBWXQRVGXVHULWXQXXSVGWXQVGUBXXPSLJZRL
    JZXXSXYDWXQXYDXUOWXQXYCWYBRVGXYCUBXXNSLJZUBXXOSLJZKWYBXXNXXOSUBUFXYEWXTXYFWYAXYEUBRWYTBLJZSLJZWX
    TXXNXYGSUBWGABSRUDUEXYHXUHWXTXYGWYLSUBXYGXUDWYLWYTWYPBRXUBUEXUFUIUEXUJUIUIXYFUBRXUABLJZSLJZWYAXX
    OXYISUBWIABSRUDUEXYJXUIWYAXYIWYMSUBXYIXUEWYMXUAWYQBRXUCUEXUGUIUEXUKUIUIUHUIUEXVHUIUMXXSXYDXXPSRU
    BVGUDUMUIUKUIUKUIXXRXYAUBVGXXQUAUMUIWKXXRSRWHWJUNUMUIUIVBVBUQVIVJ $.
$}

$( q11_401: PM *11.401, Vol. I (1910) p. 163; Lean PM.q11_401 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d ch2 y $.
  $d i j $.
  $d i k $.
  $d i t $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j t $.
  $d j x $.
  $d j y $.
  $d k t $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 x $.
  $d ps2 y $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_401 $p |- ( ( fiff2 ph2 ps2 ) -> ( fiff2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ( \ x . ( \ y . ( ( ( ps2 x ) y ) /\ ( ( ch2 x ) y ) ) ) ) ) ) $=
    ( wfiff2 tap2 wap wa tlam tlam2 wi wb wall2 v.v v.u t4_2 bt-iff0 cv-bap2a cv-iff cv-trans
    cv-red0 cv-bap0 cv-sym cv-bl2 cv-mp q11_11 v.i v.t wall df-all2 v.k v.j cv-ball00 cv-all0
    cv-cbv0 df-fiff2 q11_4 t3_3 ax-mp t2_04 )
    EEFZCDFZABACGHBAEGHZIBJKABADGHVDIBJKFZLZAVDVDMZBJKZNZVBOPVHPOEGZHZVKMZPOVHGHZVKQVLPOVGAJZHZBJHZV
    MVPVLVPPBVJHZVQMZBJHZVLVOVRBPVOOVDAJZHZWAMVRVDVDAORWAVQWAVQABOESZWBTUAUBVSPVQBJHZWCMVLVQVQBPRWCV
    KWCVKBPVJUCZWDTUAUAUDVMVPVGABOPUEUDUAUFUGVIUHUIVHGHZUHJUJZUIJZUJZVBUIUHVHUKWHUIUHUIEGZHZWJMZUHJK
    ZNZVBWHULUMWLGHZULJUJZUMJUJZWMWHUHUMEGZHZWRMZUHJZUJZUMJUJWPWFXAUIUMUMWGHUMWEUIJHZUHJUJXAWEUIUMUH
    UNXBWSUHXBUMUHUIVNHZBJHZUIJHZWSWEXDUIUMVGABUIUHUEUBXEUMWKUIJHZWSXDWKUIUMXDUHBWIHZXGMZBJHZWKXCXHB
    UHXCUIVTHZXJMXHVDVDAUIRXJXGXJXGABUIESZXKTUAUBXIUHXGBJHZXLMWKXGXGBUHRXLWJXLWJBUHWIUCZXMTUAUAUBXFU
    MWJUIJHZXNMWSWJWJUIUMRXNWRXNWRUIUHUMESZXOTUAZUAUAUOUAUPXAWOUMXAULWQHZXQMZULJUJWOWSXRUHULULWTHZUL
    WRUHJHZXTMXRWRWRUHULRXTXQXTXQUHULWQUCZYATUAZUPXRWNULXRULXFUHJHZWNYCXRYCXSXRXFWSUHULXPUBYBUAUDWNY
    CWKUIUHUMULUEUDUAUOUAUOUAWMWPUMULWLUKUDUAVBWMUIUHEEUQUDUAUAUFVCVBVELLZVBVFLVCVBIVELYDABCDEEURVCV
    BVEUSUTVCVBVEVAUTUT $.
$}

$( q11_41: PM *11.41, Vol. I (1910) p. 163; Lean PM.q11_41 at ind, ind. $)
${
  $d i j $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_41 $p |- ( ( ( ex2 ph2 ) \/ ( ex2 ps2 ) ) <-> ( ex2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) \/ ( ( ps2 x ) y ) ) ) ) ) ) $=
    ( wex2 wo tap2 wex tlam wap tlam2 v.v wb q10_42 v.u wn wall df-ex v.t v.i cv-bneg0 cv-red0
    cv-bap0 cv-neg cv-trans cv-cbv0 cv-ball00 cv-bap2a cv-all0 cv-sym df-ex2 cv-or cv-iff cv-mp
    cv-bor0 q10_11_281 cv-refl v.j cv-bl2 qiffTrans )
    CEZDEZFZACGZHZADGZHZFZAIZHZABVDJZBVFJZFZBIZKZEZLCGZHZLIZHZLDGZHZLIZHZFZAVSJZAWCJZFZAIZHZMVCVJMAV
    SWCNWEVCWJVJVTVAWDVBVTOVSJZPZOIZQZPZVAOVSRWOLOCGZJLIZHZOIZHZVAWOSWSJZPZSIQZPZWTWNXCWNTSCGJZPZTIQ
    ZPZPZSIQXCWLXIOSSWMJSWKOIJZPXIWKOSUAXJXHXJSSWPJZPZSIZQZPZOIJZXHWKXOOSWKOOVQJZPZOIZQZPZLIZJZXOVRY
    ALOOVQRZUBYCOXTLIZJZPXOXTLOUAYFXNYFOSVQJZPZSIQZLIJZXNXTYILOXRYHOSSXSJSXQOIJZPYHXQOSUAYKYGOSVQUCU
    DUEUFUBYJOYHLIJZSIQXNYHLOSUGYLXLSYLOYGLIJZPXLYGLOUAYMXKLSOCUHUDUEUIUEUEUDUEUEUBXPSXNOIJZPXHXNOSU
    AYNXGYNSTWPJZPZTIQZOIJZXGXNYQOSXLYPSTTXMJTXKSIJZPYPXKSTUAYSYOSTWPUCZUDUEUFUBYRSYPOIJZTIQXGYPOSTU
    GUUAXFTUUASYOOIJZPXFYOOSUAUUBXEOTSCUHUDUEUIUEZUEUDUEUEUDUEUFXIXBSXHXAXAXHXASSWQJZPZSIZQZPZOIJZXH
    WRUUHOSSWQRUBUUISUUGOIJZPXHUUGOSUAUUJXGUUJYRXGUUGYQOSUUEYPSTTUUFJTUUDSIJZPYPUUDSTUAUUKYOUUKYSYOU
    UDXKSTLSWPUCUBYTUEUDUEUFUBUUCUEUDUEUEUJUDUIUEUDWTXDSWSRUJUEVAWTOLCUKUJUEUEWDOWCJZPZOIZQZPZVBOWCR
    UUPLODGZJLIZHZOIZHZVBUUPSUUTJZPZSIQZPZUVAUUOUVDUUOTSDGJZPZTIQZPZPZSIQUVDUUMUVJOSSUUNJSUULOIJZPUV
    JUULOSUAUVKUVIUVKSSUUQJZPZSIZQZPZOIJZUVIUULUVPOSUULOOWAJZPZOIZQZPZLIZJZUVPWBUWBLOOWARZUBUWDOUWAL
    IZJZPUVPUWALOUAUWGUVOUWGOSWAJZPZSIQZLIJZUVOUWAUWJLOUVSUWIOSSUVTJSUVROIJZPUWIUVROSUAUWLUWHOSWAUCU
    DUEUFUBUWKOUWILIJZSIQUVOUWILOSUGUWMUVMSUWMOUWHLIJZPUVMUWHLOUAUWNUVLLSODUHUDUEUIUEUEUDUEUEUBUVQSU
    VOOIJZPUVIUVOOSUAUWOUVHUWOSTUUQJZPZTIQZOIJZUVHUVOUWROSUVMUWQSTTUVNJTUVLSIJZPUWQUVLSTUAUWTUWPSTUU
    QUCZUDUEUFUBUWSSUWQOIJZTIQUVHUWQOSTUGUXBUVGTUXBSUWPOIJZPUVGUWPOSUAUXCUVFOTSDUHUDUEUIUEZUEUDUEUEU
    DUEUFUVJUVCSUVIUVBUVBUVIUVBSSUURJZPZSIZQZPZOIJZUVIUUSUXIOSSUURRUBUXJSUXHOIJZPUVIUXHOSUAUXKUVHUXK
    UWSUVHUXHUWROSUXFUWQSTTUXGJTUXESIJZPUWQUXESTUAUXLUWPUXLUWTUWPUXEUVLSTLSUUQUCUBUXAUEUDUEUFUBUXDUE
    UDUEUEUJUDUIUEUDUVAUVESUUTRUJUEVBUVAOLDUKUJUEUEULWJOWIJZPZOIQZPZVJOWIRUXPOVIJZPZOIQZPZVJUXOUXSUX
    NUXROUXMUXQWHVHAOWFVEWGVGWFOVDJZPZOIQZPZVEWFAYBJZUYDVRYALAYDUBUYEAYEJZPUYDXTLAUAUYFUYCUYFAXRLIJZ
    OIQUYCXRLAOUGUYGUYBOUYGAXQLIJZPUYBXQLAUAUYHUYALOACUHUDUEUIUEUDUEUEVEUYDOVDRZUJUEWGOVFJZPZOIQZPZV
    GWGAUWCJZUYMWBUWBLAUWEUBUYNAUWFJZPUYMUWALAUAUYOUYLUYOAUVSLIJZOIQUYLUVSLAOUGUYPUYKOUYPAUVRLIJZPUY
    KUVRLAUAUYQUYJLOADUHUDUEUIUEUDUEUEVGUYMOVFRZUJUEULUBUDUIUDVJUXTOVIRUJUEUEUMUNVJVNHZAIZHZMVJVPMLV
    IUYTVRWBFZAVQJZAWAJZFAIZHZMLVIJZLUYTJZMAVQWANVUBVUGVUFVUHVUBYAUWBFZVUGVRYAWBUWBYDUWEULVUGVUIVUGL
    VEAIJZLVGAIJZFVUIVEVGALUOVUJYAVUKUWBVUJLUYDAIJZYAVEUYDALUYIUBVULLUYCAIJZPYAUYCALUAVUMXTVUMLUYBAI
    JZOIQXTUYBALOUGVUNXROVUNLUYAAIJZPXRUYAALUAVUOXQAOLCUHZUDUEUIUEUDUEUEVUKLUYMAIJZUWBVGUYMALUYRUBVU
    QLUYLAIJZPUWBUYLALUAVURUWAVURLUYKAIJZOIQUWAUYKALOUGVUSUVSOVUSLUYJAIJZPUVSUYJALUAVUTUVRAOLDUHZUDU
    EUIUEUDUEUEULUEUJUEVUFXQUVRFZPZOIQZPZVUHVUFOVUEJZPZOIQZPVVEOVUERVVHVVDVVGVVCOVVFVVBVVFOVUCAIJZOV
    UDAIJZFVVBVUCVUDAOUOVVIXQVVJUVRAOVQUCAOWAUCULUEUDUIUDUEVUHVVEVUHLOVNJZPZOIZQZPZAIZJZVVEUYSVVOALO
    VNRZUBVVQLVVNAIZJZPVVEVVNALUAVVTVVDVVTLVVLAIJZOIQVVDVVLALOUGVWAVVCOVWALVVKAIJZPVVCVVKALUAVWBVVBV
    WBLUYAUYJFZAIJZVVBVVKVWCALVVKOVKBIJZOVLBIJZFVWCVKVLBOUOVWEUYAVWFUYJBOVDUCBOVFUCULUEZUBVWDVUOVUTF
    VVBUYAUYJALUOVUOXQVUTUVRVUPVVAULUEUEUDUEUIUEUDUEUEUJUEUMUNUPVJVJVUAVPVJUQVUAOUYTJZPZOIZQZPZVPOUY
    TRVWLSOVOGJZSIZHZOIZHZVPVWLTVWPJZPZTIQZPZVWQVWKVWTVWKSTCGZJZSTDGZJZFZPZSIQZPZPZTIQVWTVWIVXJOTTVW
    JJTVWHOIJZPVXJVWHOTUAVXKVXIVXKTXKUVLFZPZSIQZPZOIJZVXIVWHVXOOTVWHOVVPJZVXOUYSVVOAOVVRUBVXQOVVSJZP
    VXOVVNAOUAVXRVXNVXROSVDJZSVFJZFZPZSIQZAIJZVXNVVNVYCAOVVLVYBOSSVVMJSVVKOIJZPVYBVVKOSUAVYEVYAVYESV
    WCOIJZVYAVVKVWCOSVWGUBVYFSUYAOIJZSUYJOIJZFVYAUYAUYJOSUOVYGVXSVYHVXTOSVDUCOSVFUCULUEUEUDUEUFUBVYD
    OVYBAIJZSIQVXNVYBAOSUGVYIVXMSVYIOVYAAIJZPVXMVYAAOUAVYJVXLVYJOVXSAIJZOVXTAIJZFVXLVXSVXTAOUOVYKXKV
    YLUVLASOCUHASODUHULUEUDUEUIUEUEUDUEUEUBVXPTVXNOIJZPVXIVXNOTUAVYMVXHVYMTVXMOIJZSIQVXHVXMOTSUGVYNV
    XGSVYNTVXLOIJZPVXGVXLOTUAVYOVXFVYOTXKOIJZTUVLOIJZFVXFXKUVLOTUOVYPVXCVYQVXEOSTCUHOSTDUHULUEUDUEUI
    UEUDUEUEUDUEUFVXJVWSTVXIVWRVXIURVXBJZURVXDJZFZPZURIZQZPZVWRVXHWUCWUCVXHWUAVXGURSSWUBJSVYTURIJZPV
    XGVYTURSUAWUEVXFWUESVYRURIJZSVYSURIJZFVXFVYRVYSURSUOWUFVXCWUGVXEURSVXBUCURSVXDUCULUEUDUEUFUJUDVW
    RWUDVWRTTVWNJZPZTIZQZPZOIJZWUDVWOWULOTTVWNRUBWUMTWUKOIJZPWUDWUKOTUAWUNWUCWUNTURWPJZURUUQJZFZPZUR
    IQZOIJZWUCWUKWUSOTWUIWURTURURWUJJURWUHTIJZPWURWUHTURUAWVAWUQWVAURYOUWPFZTIJZWUQWUHWVBTURWUHTSOVM
    AIJZBIJZSIJZWVBVWMWVESTVMABOSUSUBWVFTVXLSIJZWVBWVEVXLSTWVESBWPJZBUUQJZFZBIJZVXLWVDWVJBSWVDOVKAIJ
    ZOVLAIJZFWVJVKVLAOUOWVLWVHWVMWVIABOCUHABODUHULUEUBWVKSWVHBIJZSWVIBIJZFVXLWVHWVIBSUOWVNXKWVOUVLBS
    WPUCBSUUQUCULUEUEUBWVGYSUWTFWVBXKUVLSTUOYSYOUWTUWPYTUXAULUEUEUEUBWVCURYOTIJZURUWPTIJZFWUQYOUWPTU
    RUOWVPWUOWVQWUPTURWPUCTURUUQUCULUEUEUDUEUFUBWUTTWUROIJZURIQWUCWUROTURUGWVRWUAURWVRTWUQOIJZPWUAWU
    QOTUAWVSVYTWVSTWUOOIJZTWUPOIJZFVYTWUOWUPOTUOWVTVYRWWAVYSOURTCUHOURTDUHULUEUDUEUIUEUEUDUEUEUJUEUD
    UIUEUDVWQVXATVWPRUJUEVPVWQOSVOUKUJUEUEUMUNUT $.
$}

$( q10_11_28: a lemma of the Lean repository; Lean PM.q10_11_28 at ind. $)
${
  $d ph x $.
  $d ph y $.
  $d ps x $.
  $d ps y $.
  $d x y $.
  q10_11_28.1 $e |- ( ( ph x ) -> ( ps x ) ) $.
  q10_11_28 $p |- ( ( ex ph ) -> ( ex ps ) ) $=
    ( v.y wap wi tlam wall wex bt-imp0 cv-bap0 cv-imp cv-trans cv-sym cv-mp q10_11 wfimp q10_28
    df-fimp cv-refl ax-mp )
    EBFZECFZGEHZIZBJCJGZAUEABFZACFZGZAUEFZDUKUJUKAUCEHFZAUDEHFZGUJUCUDEAKULUHUMUIEABLEACLMNOPQBCRZUG
    GUFUGGBCSUNUFUGUGEBCTUGUAMPUB $.
$}

$( q11_42: PM *11.42, Vol. I (1910) p. 163; Lean PM.q11_42 at ind, ind. $)
${
  $d i j $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_42 $p |- ( ( ex2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ps2 x ) y ) ) ) ) ) -> ( ( ex2 ph2 ) /\ ( ex2 ps2 ) ) ) $=
    ( tap2 wap wa tlam tlam2 wex2 wex wi v.v q10_5 v.u wn wall df-ex bt-and0 cv-bap0 cv-and
    cv-trans cv-neg cv-all0 cv-red0 cv-bneg0 cv-ball00 cv-bap2a cv-sym cv-imp cv-mp q10_11_28
    v.t v.i cv-cbv0 v.j cv-bl2 df-ex2 cv-refl qsyl )
    ABACEZFZBADEZFZGZBHZIZJZVAKZVCKZGZAHZKZCJZDJZGZVFKZAHZKZVMLVHVMLMVRVLAMCEZFZAMDEZFZGAHZKZVTKZWBK
    ZGZLMVRFZMVLFZLAVTWBNWEWIWHWJWEOVTFZOWBFZGZPZOHQZPZWIWEOWDFZPZOHQZPWPOWDRWSWOWRWNOWQWMWQOWAAHFZO
    WCAHFZGWMWAWCAOSWTWKXAWLAOVTTAOWBTUAUBUCUDUCUBWIWPWIMOVFFZPZOHZQZPZAHZFZWPVQXFAMOVFRZUEXHMXEAHZF
    ZPWPXEAMUFXKWOXKMXCAHFZOHQWOXCAMOUGXLWNOXLMXBAHFZPWNXBAMUFXMWMXMMOVAFZOVCFZGZAHFZWMXBXPAMXBOVBBH
    FZOVDBHFZGXPVBVDBOSXRXNXSXOBOVATBOVCTUAUBZUEXQMXNAHFZMXOAHFZGWMXNXOAMSYAWKYBWLAOMCUHZAOMDUHZUAUB
    UBUCUBUDUBUCUBUBUIUBWHWKPZOHZQZPZWLPZOHZQZPZGZWJWFYHWGYLOVTRZOWBRZUAWJYMWJMVIAHFZMVJAHFZGYMVIVJA
    MSYPYHYQYLYPMXNPZOHQZPZAHFZYHVIYTAMOVARZUEUUAMYSAHFZPYHYSAMUFUUCYGUUCMYRAHFZOHQYGYRAMOUGUUDYEOUU
    DYAPYEXNAMUFYAWKYCUCUBUDUBUCUBUBYQMXOPZOHQZPZAHFZYLVJUUGAMOVCRZUEUUHMUUFAHFZPYLUUFAMUFUUJYKUUJMU
    UEAHFZOHQYKUUEAMOUGUUKYIOUUKYBPYIXOAMUFYBWLYDUCUBUDUBUCUBUBUAUBUIUBUJUKULVSVHVMVMVSOVRFZPZOHZQZP
    ZVHOVRRUUPUMOVGEFZUMHZKZOHZKZVHUUPUNUUTFZPZUNHQZPZUVAUUOUVDUUOUMUNCEZFZUMUNDEZFZGZPZUMHQZPZPZUNH
    QUVDUUMUVNOUNUNUUNFUNUULOHFZPUVNUULOUNUFUVOUVMUVOUNUMOCEZFZUMODEZFZGZPZUMHQZPZOHFZUVMUULUWCOUNUU
    LOXGFZUWCVQXFAOXIUEUWEOXJFZPUWCXEAOUFUWFUWBUWFOUMVAFZUMVCFZGZPZUMHQZAHFZUWBXEUWKAOXCUWJOUMUMXDFU
    MXBOHFZPUWJXBOUMUFUWMUWIUWMUMXPOHFZUWIXBXPOUMXTUEUWNUMXNOHFZUMXOOHFZGUWIXNXOOUMSUWOUWGUWPUWHOUMV
    ATOUMVCTUAUBUBUCUBUOUEUWLOUWJAHFZUMHQUWBUWJAOUMUGUWQUWAUMUWQOUWIAHFZPUWAUWIAOUFUWRUVTUWROUWGAHFZ
    OUWHAHFZGUVTUWGUWHAOSUWSUVQUWTUVSAUMOCUHAUMODUHUAUBUCUBUDUBUBUCUBUBUEUWDUNUWBOHFZPUVMUWBOUNUFUXA
    UVLUXAUNUWAOHFZUMHQUVLUWAOUNUMUGUXBUVKUMUXBUNUVTOHFZPUVKUVTOUNUFUXCUVJUXCUNUVQOHFZUNUVSOHFZGUVJU
    VQUVSOUNSUXDUVGUXEUVIOUMUNCUHOUMUNDUHUAUBUCUBUDUBUCUBUBUCUBUOUVNUVCUNUVMUVBUVMUPUVFFZUPUVHFZGZPZ
    UPHZQZPZUVBUVLUXKUXKUVLUXIUVKUPUMUMUXJFUMUXHUPHFZPUVKUXHUPUMUFUXMUVJUXMUMUXFUPHFZUMUXGUPHFZGUVJU
    XFUXGUPUMSUXNUVGUXOUVIUPUMUVFTUPUMUVHTUAUBUCUBUOUIUCUVBUXLUVBUNUNUURFZPZUNHZQZPZOHFZUXLUUSUXTOUN
    UNUURRUEUYAUNUXSOHFZPUXLUXSOUNUFUYBUXKUYBUNUPUVPFZUPUVRFZGZPZUPHQZOHFZUXKUXSUYGOUNUXQUYFUNUPUPUX
    RFUPUXPUNHFZPUYFUXPUNUPUFUYIUYEUYIUPUNUVPFZUNUVRFZGZUNHFZUYEUXPUYLUNUPUXPUNUMOVEAHFZBHFZUMHFZUYL
    UUQUYOUMUNVEABOUMUQUEUYPUNUVTUMHFZUYLUYOUVTUMUNUYOUMBUVPFZBUVRFZGZBHFZUVTUYNUYTBUMUYNOVBAHFZOVDA
    HFZGUYTVBVDAOSVUBUYRVUCUYSABOCUHABODUHUAUBUEVUAUMUYRBHFZUMUYSBHFZGUVTUYRUYSBUMSVUDUVQVUEUVSBUMUV
    PTBUMUVRTUAUBUBUEUYQUNUVQUMHFZUNUVSUMHFZGUYLUVQUVSUMUNSVUFUYJVUGUYKUMUNUVPTZUMUNUVRTZUAUBUBUBUEU
    YMUPUYJUNHFZUPUYKUNHFZGUYEUYJUYKUNUPSVUJUYCVUKUYDUNUPUVPTUNUPUVRTUAUBUBUCUBUOUEUYHUNUYFOHFZUPHQU
    XKUYFOUNUPUGVULUXIUPVULUNUYEOHFZPUXIUYEOUNUFVUMUXHVUMUNUYCOHFZUNUYDOHFZGUXHUYCUYDOUNSVUNUXFVUOUX
    GOUPUNCUHOUPUNDUHUAUBUCUBUDUBUBUCUBUBUIUBUCUDUBUCUVAUVEUNUUTRUIUBVHUVAOUMVGURUIUBUBVMUSUJUKAWFMH
    ZFZAWGMHZFZGZAHZKZVUPKZVURKZGZLVMVPLAVUPVURNVVBVMVVEVPVVBOVVAFZPZOHQZPZVMOVVARVVIOVLFZPZOHQZPZVM
    VVHVVLVVGVVKOVVFVVJVUTVKAOVUQVIVUSVJVUQYTVIVUQAYHMHZFZYTWFYHMAYNUEVVOAYGMHZFZPYTYGMAUFVVQYSVVQAY
    EMHFZOHQYSYEMAOUGVVRYROVVRAWKMHFZPYRWKMAUFVVSXNMOACUHUCUBUDUBUCUBUBVIYTUUBUIUBVUSUUGVJVUSAYLMHZF
    ZUUGWGYLMAYOUEVWAAYKMHZFZPUUGYKMAUFVWCUUFVWCAYIMHFZOHQUUFYIMAOUGVWDUUEOVWDAWLMHFZPUUEWLMAUFVWEXO
    MOADUHUCUBUDUBUCUBUBVJUUGUUIUIUBUAUEUCUDUCVMVVMOVLRUIUBUBVVCVNVVDVOVVCOVUPFZPZOHZQZPZVNOVUPRVWJM
    UVPFMHZKZOHZKZVNVWJUMVWMFZPZUMHQZPZVWNVWIVWQVWIUNUMCEFZPZUNHQZPZPZUMHQVWQVWGVXCOUMUMVWHFUMVWFOHF
    ZPVXCVWFOUMUFVXDVXBVXDUMUVQPZUMHZQZPZOHFZVXBVWFVXHOUMVWFOVVNFZVXHWFYHMOYNUEVXJOVVPFZPVXHYGMOUFVX
    KVXGVXKOUMVTFZPZUMHQZMHFZVXGYGVXNMOYEVXMOUMUMYFFUMWKOHFZPVXMWKOUMUFVXPVXLOUMVTTUCUBUOUEVXOOVXMMH
    FZUMHQVXGVXMMOUMUGVXQVXEUMVXQOVXLMHFZPVXEVXLMOUFVXRUVQMUMOCUHUCUBUDUBUBUCUBUBUEVXIUMVXGOHFZPVXBV
    XGOUMUFVXSVXAVXSUMUYJPZUNHQZOHFZVXAVXGVYAOUMVXEVXTUMUNUNVXFFVUFPVXTUVQUMUNUFVUFUYJVUHUCUBUOUEVYB
    UMVXTOHFZUNHQVXAVXTOUMUNUGVYCVWTUNVYCUMUYJOHFZPVWTUYJOUMUFVYDVWSOUNUMCUHUCUBUDUBZUBUCUBUBUCUBUOV
    XCVWPUMVXBVWOVWOVXBVWOUMUMVWKFZPZUMHZQZPZOHFZVXBVWLVYJOUMUMVWKRUEVYKUMVYIOHFZPVXBVYIOUMUFVYLVXAV
    YLVYBVXAVYIVYAOUMVYGVXTUMUNUNVYHFUNVYFUMHFZPVXTVYFUMUNUFVYMUYJVYMVUFUYJVYFUVQUMUNMUMUVPTUEVUHUBU
    CUBUOUEVYEUBUCUBUBUIUCUDUBUCVWNVWRUMVWMRUIUBVNVWNOMCURUIUBUBVVDOVURFZPZOHZQZPZVOOVURRVYRMUVRFMHZ
    KZOHZKZVOVYRUMWUAFZPZUMHQZPZWUBVYQWUEVYQUNUMDEFZPZUNHQZPZPZUMHQWUEVYOWUKOUMUMVYPFUMVYNOHFZPWUKVY
    NOUMUFWULWUJWULUMUVSPZUMHZQZPZOHFZWUJVYNWUPOUMVYNOVVTFZWUPWGYLMOYOUEWUROVWBFZPWUPYKMOUFWUSWUOWUS
    OUMWBFZPZUMHQZMHFZWUOYKWVBMOYIWVAOUMUMYJFUMWLOHFZPWVAWLOUMUFWVDWUTOUMWBTUCUBUOUEWVCOWVAMHFZUMHQW
    UOWVAMOUMUGWVEWUMUMWVEOWUTMHFZPWUMWUTMOUFWVFUVSMUMODUHUCUBUDUBUBUCUBUBUEWUQUMWUOOHFZPWUJWUOOUMUF
    WVGWUIWVGUMUYKPZUNHQZOHFZWUIWUOWVIOUMWUMWVHUMUNUNWUNFVUGPWVHUVSUMUNUFVUGUYKVUIUCUBUOUEWVJUMWVHOH
    FZUNHQWUIWVHOUMUNUGWVKWUHUNWVKUMUYKOHFZPWUHUYKOUMUFWVLWUGOUNUMDUHUCUBUDUBZUBUCUBUBUCUBUOWUKWUDUM
    WUJWUCWUCWUJWUCUMUMVYSFZPZUMHZQZPZOHFZWUJVYTWVROUMUMVYSRUEWVSUMWVQOHFZPWUJWVQOUMUFWVTWUIWVTWVJWU
    IWVQWVIOUMWVOWVHUMUNUNWVPFUNWVNUMHFZPWVHWVNUMUNUFWWAUYKWWAVUGUYKWVNUVSUMUNMUMUVRTUEVUIUBUCUBUOUE
    WVMUBUCUBUBUIUCUDUBUCWUBWUFUMWUARUIUBVOWUBOMDURUIUBUBUAUJUKUT $.
$}

$( q11_421: PM *11.421, Vol. I (1910) p. 163; Lean PM.q11_421 at ind, ind. $)
${
  $d d m $.
  $d d n $.
  $d d o $.
  $d d ph2 $.
  $d d ps2 $.
  $d d u $.
  $d d v $.
  $d d x $.
  $d d y $.
  $d i ps2 $.
  $d i t $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k x $.
  $d k y $.
  $d m n $.
  $d m o $.
  $d m ph2 $.
  $d m ps2 $.
  $d m u $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d n o $.
  $d n ph2 $.
  $d n ps2 $.
  $d n u $.
  $d n v $.
  $d n x $.
  $d n y $.
  $d o ph2 $.
  $d o ps2 $.
  $d o u $.
  $d o v $.
  $d o x $.
  $d o y $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_421 $p |- ( ( ( all2 ph2 ) \/ ( all2 ps2 ) ) -> ( all2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) \/ ( ( ps2 x ) y ) ) ) ) ) ) $=
    ( wall2 wo tap2 wap wn tlam tlam2 wex2 wa t4_51 wb v.u v.v q11_25 v.n v.m wex df-ex2 v.o
    wall df-ex v.d cv-bneg0 cv-red0 cv-bl2 cv-bap2a cv-neg cv-trans cv-bap0 cv-cbv0 cv-ball00
    cv-all0 cv-sym df-all2 cv-iff cv-mp t4_13 qiffSymm bt-iff0 q11_11 wfiff2 wi q11_33 df-fiff2
    cv-refl cv-imp ax-mp qiffTrans v.t v.i qandI t4_39 qiffMpr q11_42 bt-and0 cv-and t2_16 v.j
    v.k t4_56 qiffNeg cv-bor0 cv-or qiffMp qsyl )
    CEZDEZFZABACGZHZIZBJKZLZABADGZHZIZBJKZLZMZIZAWNWSFZBJKZEZXDWLXDWQIZXBIZFZWLWQXBNXHWJOZXIWKOZMXJW
    LOXKXLXHAWOIZBJKZEZWJPQPCGHZIZQJKZLZIZABAXRGHZIZBJKZEZOXHXOOABXRRXTXHYDXOXSWQXSSTXRGHZSJZUAZTJZU
    AZWQTSXRUBYIUCYHHZIZUCJZUDZIZWQUCYHUEYNTUCWPGHZTJZUAZUCJZUAZWQYNSYRHZIZSJZUDZIZYSYMUUCYMTUFCGHZI
    ZIZTJUDZIZIZUFJUDZUUCYKUUJUCUFUFYLHUFYJUCJHZIUUJYJUCUFUGUULUUIUULUFUFUCCGZHZIZIZUFJZUDZIZUCJHZUU
    IYJUUSUCUFYJUCUCYFHZIZUCJZUDZIZTJHZUUSYGUVETUCUCYFUEUHUVFUCUVDTJHZIUUSUVDTUCUGUVGUURUVGUCUFTCGZH
    ZIZIZUFJUDZTJHZUURUVDUVLTUCUVBUVKUCUFUFUVCHUFUVAUCJHZIUVKUVAUCUFUGUVNUVJUVNUFUCUVHHZIZUCJHZUVJUV
    AUVPUCUFUVAUCSTXQPJZHZQJHZSJHZUVPYEUVTSUCXQPQTSUIUHUWAUCSUVHHZIZSJHZUVPUVTUWCSUCUVTSQUVHHZIZQJHZ
    UWCUVSUWFQSUVSTXPPJZHZIUWFXPPTUGUWIUWEPQTCUJUKULZUHUWGSUWEQJHZIUWCUWEQSUGUWKUWBQSUVHUMUKULZULUHU
    WDUCUWBSJHZIUVPUWBSUCUGUWMUVOSUCUVHUMUKULZULULUHUVQUFUVOUCJHZIUVJUVOUCUFUGUWOUVIUCUFUVHUMUKULZUL
    UKULUNUHUVMUCUVKTJHZUFJUDUURUVKTUCUFUOUWQUUPUFUWQUCUVJTJHZIUUPUVJTUCUGUWRUUOUWRUCUVITJHZIUUOUVIT
    UCUGUWSUUNTUFUCCUJUKULZUKULUPULULUKULULUHUUTUFUURUCJZHZIUUIUURUCUFUGUXBUUHUXBUFTUUMHZIZIZTJUDZUC
    JHZUUHUURUXFUCUFUUPUXEUFTTUUQHTUUOUFJHZIUXEUUOUFTUGUXHUXDUXHTUUNUFJHZIUXDUUNUFTUGUXIUXCUFTUUMUMU
    KULZUKULUNUHUXGUFUXEUCJHZTJUDUUHUXEUCUFTUOUXKUUGTUXKUFUXDUCJHZIUUGUXDUCUFUGUXLUUFUXLUFUXCUCJHZIU
    UFUXCUCUFUGUXMUUEUCTUFCUJUKULZUKULUPULULUKULULUKULUNUUCUUKUUAUUJSUFUFUUBHUFYTSJHZIUUJYTSUFUGUXOU
    UIUXOUFUFSCGZHZIZIZUFJZUDZIZSJHZUUIYTUYBSUFYTSSYPHZIZSJZUDZIZUCJHZUYBYQUYHUCSSYPUEUHUYISUYGUCJHZ
    IUYBUYGUCSUGUYJUYAUYJSUXAHZUYAUYGUURUCSUYEUUPSUFUFUYFHUFUYDSJHZIUUPUYDSUFUGUYLUUOUYLUFSUUMHZIZSJ
    HZUUOUYDUYNSUFUYDSTUCWOAJZHZBJHZTJHZUYNYOUYRTSWOABUCTUIUHUYSSUXDTJHZUYNUYRUXDTSUYRTBUUMHZIZBJZHZ
    UXDUYQVUBBTUYQUCWNAJZHZIVUBWNAUCUGVUFVUAABUCCUJZUKULZUHVUDTVUABJZHZIUXDVUABTUGVUJUXCBTUUMUMUKULZ
    ULUHUYTSUXCTJHZIUYNUXCTSUGVULUYMTSUUMUMUKULZULULUHUYOUFUYMSJHZIUUOUYMSUFUGVUNUUNSUFUUMUMZUKULZUL
    UKULUNUHUYKSUUPUCJHZUFJUDUYAUUPUCSUFUOVUQUXSUFVUQSUUOUCJHZIUXSUUOUCSUGVURUXRVURSUUNUCJHZIUXRUUNU
    CSUGVUSUXQUCUFSCUJUKULZUKULUPULULUKULULUHUYCUFUYASJHZIUUIUYASUFUGVVAUUHVVAUFTUXPHZIZIZTJUDZSJHZU
    UHUYAVVESUFUXSVVDUFTTUXTHTUXRUFJHZIVVDUXRUFTUGVVGVVCVVGTUXQUFJHZIVVCUXQUFTUGVVHVVBUFTUXPUMUKULZU
    KULUNUHVVFUFVVDSJHZTJUDUUHVVDSUFTUOVVJUUGTVVJUFVVCSJHZIUUGVVCSUFUGVVKUUFVVKUFVVBSJHZIUUFVVBSUFUG
    VVLUUESTUFCUJUKULZUKULUPULULUKULULUKULUNUQULUKYSUUDSYRUEUQULWQYSUCTWPUBUQULULULZUKYDSTYCGHZSJUDZ
    TJUDZXOTSYCURVVQSTXNGHZSJUDZTJUDZXOVVPVVSTVVOVVRSVVOSTYBAJHZBJHZVVRYBABTSUIVWBUWCIZVVRVWBSBUVHHZ
    IZIZBJHZVWCVWAVWFBSVWATYAAJHZIVWFYAATUGVWHVWEVWHTBAUVRHZQJHZAJHZVWEYAVWJATXQPQABUIUHVWKTUYPHZVWE
    VWJWOATVWJBQWMHZIZQJHZWOVWIVWNQBVWIAUWHHZIVWNXPPAUGVWPVWMPQACUJUKULZUHVWOBVWMQJHZIWOVWMQBUGVWRWN
    QBWMUMUKULZULUHVWLTVUEHZIVWEWNATUGVWTVWDABTCUJZUKULZULULZUKULUHVWGSVWEBJHZIVWCVWEBSUGVXDUWCVXDSV
    WDBJHZIUWCVWDBSUGVXEUWBBSUVHUMZUKULZUKULZULVWCSTXMAJZHZBJHZVVRVXKVWCVXKVWGVWCVXJVWFBSVXJVWLIVWFW
    OATUGVWLVWEVXBUKULUHVXHULZUQVVRVXKXMABTSUIZUQULULULUPUPXOVVTTSXNURUQULULUSUTAXMWNOZBJKZEZXOWJOZQ
    PVXOPQCGZHZIZIZVXSOZPQVXOGHZVXSVYAVXSVAVBVYBPQVXNAJZHZBJHZVYCVYFVYBVYFPBVXRHZIZIZVYGOZBJHZVYBVYE
    VYJBPVYEQVXIHZQVUEHZOVYJXMWNAQVCVYLVYIVYMVYGVYLQUYPHZIVYIWOAQUGVYNVYHVYNVYMIVYHWNAQUGVYMVYGABQCU
    JZUKULUKULVYOUSULUHVYKPVYIBJHZPVYGBJHZOVYBVYIVYGBPVCVYPVYAVYQVXSVYPPVYHBJHZIVYAVYHBPUGVYRVXTVYRV
    YQIVXTVYGBPUGVYQVXSBPVXRUMZUKULUKULVYSUSULULUQVYCVYFVXNABQPUIUQULUTVDXNCVEZVXQVFVXPVXQVFXNCVGVYT
    VXPVXQVXQVYTTVVRUWBOZSJKZEZVXPTSXNCVHWUCUFUCWUBGHZUFJUDZUCJUDZVXPUCUFWUBURWUFUFUCVXOGHZUFJUDZUCJ
    UDZVXPWUEWUHUCWUDWUGUFWUDUFUCWUATJHZSJHZWUGWUATSUCUFUIWUKUUPUUNOZWUGWUKUFUYNIZUYMOZSJHZWULWUJWUN
    SUFWUJUCVVRTJHZUCUWBTJHZOWUNVVRUWBTUCVCWUPWUMWUQUYMWUPUCVXKTJHZWUMVVRVXKTUCVXMUHWURUCVWCTJHZWUMV
    XKVWCTUCVXLUHWUSUCUWCTJHZIWUMUWCTUCUGWUTUYNWUTWUQIUYNUWBTUCUGWUQUYMTSUCCUJZUKULZUKULULULWVAUSULU
    HWUOUFWUMSJHZVUNOWULWUMUYMSUFVCWVCUUPVUNUUNWVCUYOIUUPUYNSUFUGUYOUUOVUPUKULVUOUSULULWULUFUCVYDHZB
    JHZWUGWVEWULWVEUFVUBIZVUAOZBJHZWULWVDWVGBUFWVDUCVXIHZVUFOWVGXMWNAUCVCWVIWVFVUFVUAWVIUYQIWVFWOAUC
    UGUYQVUBVUHUKULVUGUSULUHWVHUFWVFBJHZUFVUIHZOWULWVFVUABUFVCWVJUUPWVKUUNWVJUFVUCHZIUUPVUBBUFUGWVLU
    UOWVLWVKIUUOVUABUFUGWVKUUNBUFUUMUMZUKULZUKULWVMUSULULUQWUGWVEVXNABUCUFUIUQULULULUPUPVXPWUIUCUFVX
    OURUQULULULVXQVIVJUTVKVLXIAWTIZBJKZEZWKPQPDGHZIZQJKZLZIZABAWVTGHZIZBJKZEZOXIWVQOABWVTRWWBXIWWFWV
    QWWAXBWWASTWVTGHZSJZUAZTJZUAZXBTSWVTUBWWKUCWWJHZIZUCJZUDZIZXBUCWWJUEWWPTUCXAGHZTJZUAZUCJZUAZXBWW
    PSWWTHZIZSJZUDZIZWXAWWOWXEWWOTUFDGHZIZIZTJUDZIZIZUFJUDZWXEWWMWXLUCUFUFWWNHUFWWLUCJHZIWXLWWLUCUFU
    GWXNWXKWXNUFUFUCDGZHZIZIZUFJZUDZIZUCJHZWXKWWLWYAUCUFWWLUCUCWWHHZIZUCJZUDZIZTJHZWYAWWIWYGTUCUCWWH
    UEUHWYHUCWYFTJHZIWYAWYFTUCUGWYIWXTWYIUCUFTDGZHZIZIZUFJUDZTJHZWXTWYFWYNTUCWYDWYMUCUFUFWYEHUFWYCUC
    JHZIWYMWYCUCUFUGWYPWYLWYPUFUCWYJHZIZUCJHZWYLWYCWYRUCUFWYCUCSTWVSPJZHZQJHZSJHZWYRWWGXUBSUCWVSPQTS
    UIUHXUCUCSWYJHZIZSJHZWYRXUBXUESUCXUBSQWYJHZIZQJHZXUEXUAXUHQSXUATWVRPJZHZIXUHWVRPTUGXUKXUGPQTDUJU
    KULZUHXUISXUGQJHZIXUEXUGQSUGXUMXUDQSWYJUMUKULZULUHXUFUCXUDSJHZIWYRXUDSUCUGXUOWYQSUCWYJUMUKULZULU
    LUHWYSUFWYQUCJHZIWYLWYQUCUFUGXUQWYKUCUFWYJUMUKULZULUKULUNUHWYOUCWYMTJHZUFJUDWXTWYMTUCUFUOXUSWXRU
    FXUSUCWYLTJHZIWXRWYLTUCUGXUTWXQXUTUCWYKTJHZIWXQWYKTUCUGXVAWXPTUFUCDUJUKULZUKULUPULULUKULULUHWYBU
    FWXTUCJZHZIWXKWXTUCUFUGXVDWXJXVDUFTWXOHZIZIZTJUDZUCJHZWXJWXTXVHUCUFWXRXVGUFTTWXSHTWXQUFJHZIXVGWX
    QUFTUGXVJXVFXVJTWXPUFJHZIXVFWXPUFTUGXVKXVEUFTWXOUMUKULZUKULUNUHXVIUFXVGUCJHZTJUDWXJXVGUCUFTUOXVM
    WXITXVMUFXVFUCJHZIWXIXVFUCUFUGXVNWXHXVNUFXVEUCJHZIWXHXVEUCUFUGXVOWXGUCTUFDUJUKULZUKULUPULULUKULU
    LUKULUNWXEWXMWXCWXLSUFUFWXDHUFWXBSJHZIWXLWXBSUFUGXVQWXKXVQUFUFSDGZHZIZIZUFJZUDZIZSJHZWXKWXBXWDSU
    FWXBSSWWRHZIZSJZUDZIZUCJHZXWDWWSXWJUCSSWWRUEUHXWKSXWIUCJHZIXWDXWIUCSUGXWLXWCXWLSXVCHZXWCXWIWXTUC
    SXWGWXRSUFUFXWHHUFXWFSJHZIWXRXWFSUFUGXWNWXQXWNUFSWXOHZIZSJHZWXQXWFXWPSUFXWFSTUCWTAJZHZBJHZTJHZXW
    PWWQXWTTSWTABUCTUIUHXXASXVFTJHZXWPXWTXVFTSXWTTBWXOHZIZBJZHZXVFXWSXXDBTXWSUCWSAJZHZIXXDWSAUCUGXXH
    XXCABUCDUJZUKULZUHXXFTXXCBJZHZIXVFXXCBTUGXXLXVEBTWXOUMUKULZULUHXXBSXVETJHZIXWPXVETSUGXXNXWOTSWXO
    UMUKULZULULUHXWQUFXWOSJHZIWXQXWOSUFUGXXPWXPSUFWXOUMZUKULZULUKULUNUHXWMSWXRUCJHZUFJUDXWCWXRUCSUFU
    OXXSXWAUFXXSSWXQUCJHZIXWAWXQUCSUGXXTXVTXXTSWXPUCJHZIXVTWXPUCSUGXYAXVSUCUFSDUJUKULZUKULUPULULUKUL
    ULUHXWEUFXWCSJHZIWXKXWCSUFUGXYCWXJXYCUFTXVRHZIZIZTJUDZSJHZWXJXWCXYGSUFXWAXYFUFTTXWBHTXVTUFJHZIXY
    FXVTUFTUGXYIXYEXYITXVSUFJHZIXYEXVSUFTUGXYJXYDUFTXVRUMUKULZUKULUNUHXYHUFXYFSJHZTJUDWXJXYFSUFTUOXY
    LWXITXYLUFXYESJHZIWXIXYESUFUGXYMWXHXYMUFXYDSJHZIWXHXYDSUFUGXYNWXGSTUFDUJUKULZUKULUPULULUKULULUKU
    LUNUQULUKWXAWXFSWWTUEUQULXBWXAUCTXAUBUQULULULZUKWWFSTWWEGHZSJUDZTJUDZWVQTSWWEURXYSSTWVPGHZSJUDZT
    JUDZWVQXYRYUATXYQXYTSXYQSTWWDAJHZBJHZXYTWWDABTSUIYUDXUEIZXYTYUDSBWYJHZIZIZBJHZYUEYUCYUHBSYUCTWWC
    AJHZIYUHWWCATUGYUJYUGYUJTBAWYTHZQJHZAJHZYUGWWCYULATWVSPQABUIUHYUMTXWRHZYUGYULWTATYULBQWRHZIZQJHZ
    WTYUKYUPQBYUKAXUJHZIYUPWVRPAUGYURYUOPQADUJUKULZUHYUQBYUOQJHZIWTYUOQBUGYUTWSQBWRUMUKULZULUHYUNTXX
    GHZIYUGWSATUGYVBYUFABTDUJZUKULZULULZUKULUHYUISYUGBJHZIYUEYUGBSUGYVFXUEYVFSYUFBJHZIXUEYUFBSUGYVGX
    UDBSWYJUMZUKULZUKULZULYUESTWVOAJZHZBJHZXYTYVMYUEYVMYUIYUEYVLYUHBSYVLYUNIYUHWTATUGYUNYUGYVDUKULUH
    YVJULZUQXYTYVMWVOABTSUIZUQULULULUPUPWVQYUBTSWVPURUQULULUSUTAWVOWSOZBJKZEZWVQWKOZVMVNYVQVNVMDGZHZ
    IZIZYWAOZVNVMYVQGHZYWAYWCYWAVAVBYWDVNVMYVPAJZHZBJHZYWEYWHYWDYWHVNBYVTHZIZIZYWIOZBJHZYWDYWGYWLBVN
    YWGVMYVKHZVMXXGHZOYWLWVOWSAVMVCYWNYWKYWOYWIYWNVMXWRHZIYWKWTAVMUGYWPYWJYWPYWOIYWJWSAVMUGYWOYWIABV
    MDUJZUKULUKULYWQUSULUHYWMVNYWKBJHZVNYWIBJHZOYWDYWKYWIBVNVCYWRYWCYWSYWAYWRVNYWJBJHZIYWCYWJBVNUGYW
    TYWBYWTYWSIYWBYWIBVNUGYWSYWABVNYVTUMZUKULUKULYXAUSULULUQYWEYWHYVPABVMVNUIUQULUTVDWVPDVEZYVSVFYVR
    YVSVFWVPDVGYXBYVRYVSYVSYXBTXYTXUDOZSJKZEZYVRTSWVPDVHYXEUFUCYXDGHZUFJUDZUCJUDZYVRUCUFYXDURYXHUFUC
    YVQGHZUFJUDZUCJUDZYVRYXGYXJUCYXFYXIUFYXFUFUCYXCTJHZSJHZYXIYXCTSUCUFUIYXMWXRWXPOZYXIYXMUFXWPIZXWO
    OZSJHZYXNYXLYXPSUFYXLUCXYTTJHZUCXUDTJHZOYXPXYTXUDTUCVCYXRYXOYXSXWOYXRUCYVMTJHZYXOXYTYVMTUCYVOUHY
    XTUCYUETJHZYXOYVMYUETUCYVNUHYYAUCXUETJHZIYXOXUETUCUGYYBXWPYYBYXSIXWPXUDTUCUGYXSXWOTSUCDUJZUKULZU
    KULULULYYCUSULUHYXQUFYXOSJHZXXPOYXNYXOXWOSUFVCYYEWXRXXPWXPYYEXWQIWXRXWPSUFUGXWQWXQXXRUKULXXQUSUL
    ULYXNUFUCYWFHZBJHZYXIYYGYXNYYGUFXXDIZXXCOZBJHZYXNYYFYYIBUFYYFUCYVKHZXXHOYYIWVOWSAUCVCYYKYYHXXHXX
    CYYKXWSIYYHWTAUCUGXWSXXDXXJUKULXXIUSULUHYYJUFYYHBJHZUFXXKHZOYXNYYHXXCBUFVCYYLWXRYYMWXPYYLUFXXEHZ
    IWXRXXDBUFUGYYNWXQYYNYYMIWXQXXCBUFUGYYMWXPBUFWXOUMZUKULZUKULYYOUSULULUQYXIYYGYVPABUCUFUIUQULULUL
    UPUPYVRYXKUCUFYVQURUQULULULYVSVIVJUTVKVLVOXHXIWJWKVPVKVLVQXDAWOWTMZBJKZLZIZXGYYSXCVFZXDYYTVFAYAW
    WCMZBJKZLZXSWWAMZVFUUUAABXRWVTVRUUUDYYSUUUEXCUUUDSTUUUCGHZSJZUAZTJZUAZYYSTSUUUCUBUUUJUCUUUIHZIZU
    CJZUDZIZYYSUCUUUIUEUUUOTUCYYRGHZTJZUAZUCJZUAZYYSUUUOSUUUSHZIZSJZUDZIZUUUTUUUNUUVDUUUNUUFWXHMZIZT
    JUDZIZIZUFJUDZUUVDUUULUUVJUCUFUFUUUMHUFUUUKUCJHZIUUVJUUUKUCUFUGUUVLUUVIUUVLUFUUOWXQMZIZUFJZUDZIZ
    UCJHZUUVIUUUKUUVQUCUFUUUKUCUCUUUGHZIZUCJZUDZIZTJHZUUVQUUUHUUWCTUCUCUUUGUEUHUUWDUCUUWBTJHZIUUVQUU
    WBTUCUGUUWEUUVPUUWEUCUVJWYLMZIZUFJUDZTJHZUUVPUUWBUUWHTUCUUVTUUWGUCUFUFUUWAHUFUUVSUCJHZIUUWGUUVSU
    CUFUGUUWJUUWFUUWJUFUVPWYRMZUCJHZUUWFUUVSUUWKUCUFUUVSUCSTUUUBAJHZBJHZSJHZUUWKUUUFUUWNSUCUUUBABTSU
    IUHUUWOUCUWCXUEMZSJHZUUWKUUWNUUWPSUCUUWNSVWEYUGMZBJHZUUWPUUWMUUWRBSUUWMVWHYUJMUUWRYAWWCATVSVWHVW
    EYUJYUGVXCYVEVTULUHUUWSVXDYVFMUUWPVWEYUGBSVSVXDUWCYVFXUEVXGYVIVTULZULUHUUWQUWDXUFMUUWKUWCXUESUCV
    SUWDUVPXUFWYRUWNXUPVTULZULULUHUUWLUVQWYSMUUWFUVPWYRUCUFVSUVQUVJWYSWYLUWPXURVTULZULUKULUNUHUUWIUC
    UUWGTJHZUFJUDUUVPUUWGTUCUFUOUUXCUUVNUFUUXCUCUUWFTJHZIUUVNUUWFTUCUGUUXDUUVMUUXDUWRXUTMUUVMUVJWYLT
    UCVSUWRUUOXUTWXQUWTXVBVTULUKULUPULZULUKULULUHUUVRUFUUVPUCJZHZIUUVIUUVPUCUFUGUUXGUUVHUUXGUFUXDXVF
    MZIZTJUDZUCJHZUUVHUUVPUUXJUCUFUUVNUUXIUFTTUUVOHTUUVMUFJHZIUUXIUUVMUFTUGUUXLUUXHUUXLUXHXVJMUUXHUU
    OWXQUFTVSUXHUXDXVJXVFUXJXVLVTULUKULUNUHUUXKUFUUXIUCJHZTJUDUUVHUUXIUCUFTUOUUXMUUVGTUUXMUFUUXHUCJH
    ZIUUVGUUXHUCUFUGUUXNUUVFUUXNUXLXVNMUUVFUXDXVFUCUFVSUXLUUFXVNWXHUXNXVPVTULUKULUPULULUKULZULUKULUN
    UUVDUUVKUUVBUUVJSUFUFUUVCHUFUUVASJHZIUUVJUUVASUFUGUUXPUUVIUUXPUFUXRXVTMZIZUFJZUDZIZSJHZUUVIUUVAU
    UYASUFUUVASSUUUQHZIZSJZUDZIZUCJHZUUYAUUURUUYGUCSSUUUQUEUHUUYHSUUYFUCJHZIUUYAUUYFUCSUGUUYIUUXTUUY
    ISUUXFHZUUXTUUYFUUVPUCSUUYDUUVNSUFUFUUYEHUFUUYCSJHZIUUVNUUYCSUFUGUUYKUUVMUUYKUFUYNXWPMZSJHZUUVMU
    UYCUUYLSUFUUYCSTUCYYQAJZHZBJHZTJHZUUYLUUUPUUYPTSYYQABUCTUIUHUUYQSUUXHTJHZUUYLUUYPUUXHTSUUYPTVUBX
    XDMZBJZHZUUXHUUYOUUYSBTUUYOUYQXWSMUUYSWOWTAUCVSUYQVUBXWSXXDVUHXXJVTULZUHUVUAVUDXXFMUUXHVUBXXDBTV
    SVUDUXDXXFXVFVUKXXMVTULULUHUUYRUYTXXBMUUYLUXDXVFTSVSUYTUYNXXBXWPVUMXXOVTULULULUHUUYMUYOXWQMUUVMU
    YNXWPSUFVSUYOUUOXWQWXQVUPXXRVTULZULUKULUNUHUUYJSUUVNUCJHZUFJUDUUXTUUVNUCSUFUOUVUDUUXRUFUVUDSUUVM
    UCJHZIUUXRUUVMUCSUGUVUEUUXQUVUEVURXXTMUUXQUUOWXQUCSVSVURUXRXXTXVTVUTXYBVTULUKULUPULULUKULULUHUUY
    BUFUUXTSJHZIUUVIUUXTSUFUGUVUFUUVHUVUFUFVVCXYEMZIZTJUDZSJHZUUVHUUXTUVUISUFUUXRUVUHUFTTUUXSHTUUXQU
    FJHZIUVUHUUXQUFTUGUVUKUVUGUVUKVVGXYIMUVUGUXRXVTUFTVSVVGVVCXYIXYEVVIXYKVTULUKULUNUHUVUJUFUVUHSJHZ
    TJUDUUVHUVUHSUFTUOUVULUUVGTUVULUFUVUGSJHZIUUVGUVUGSUFUGUVUMUUVFUVUMVVKXYMMUUVFVVCXYESUFVSVVKUUFX
    YMWXHVVMXYOVTULUKULUPULULUKULULUKULUNUQZULUKUUUTUUVESUUUSUEUQZULYYSUUUTUCTYYRUBUQZULULULXSWQWWAX
    BVVNXYPVTVJUTYYSXCWAVKYYTXGYYTAYYQIZBJKZEZXGPXQWVSMZQJKZLZIZABAUVVAGHZIZBJKZEZOYYTUVUSOABUVVARUV
    VCYYTUVVGUVUSUVVBYYSUVVBSTUVVAGHZSJZUAZTJZUAZYYSTSUVVAUBUVVLUCUVVKHZIZUCJZUDZIZYYSUCUVVKUEUVVQUU
    UTYYSUVVQUUVEUUUTUVVPUUVDUVVPUUVKUUVDUVVNUUVJUCUFUFUVVOHUFUVVMUCJHZIUUVJUVVMUCUFUGUVVRUUVIUVVRUU
    VRUUVIUVVMUUVQUCUFUVVMUCUCUVVIHZIZUCJZUDZIZTJHZUUVQUVVJUVWCTUCUCUVVIUEUHUVWDUCUVWBTJHZIUUVQUVWBT
    UCUGUVWEUUVPUVWEUUWIUUVPUVWBUUWHTUCUVVTUUWGUCUFUFUVWAHUFUVVSUCJHZIUUWGUVVSUCUFUGUVWFUUWFUVWFUUWL
    UUWFUVVSUUWKUCUFUVVSUCSTUVUTPJZHZQJHZSJHZUUWKUVVHUVWISUCUVUTPQTSUIUHUVWJUUWQUUWKUVWIUUWPSUCUVWIS
    UWFXUHMZQJHZUUWPUVWHUVWKQSUVWHUVSXUAMUVWKXQWVSPTVSUVSUWFXUAXUHUWJXULVTULUHUVWLUWGXUIMUUWPUWFXUHQ
    SVSUWGUWCXUIXUEUWLXUNVTULULUHUUXAULULUHUUXBULUKULUNUHUUXEULUKULULUHUUXOULUKULUNUVUNULUKUVUOULUVU
    PULULULUKUVVGSTUVVFGHZSJUDZTJUDZUVUSTSUVVFURUVWOSTUVURGHZSJUDZTJUDZUVUSUVWNUVWQTUVWMUVWPSUVWMSTU
    VVEAJHZBJHZUVWPUVVEABTSUIUVWTUUWPIZUVWPUVWTSUUWRIZBJHZUVXAUVWSUVXBBSUVWSTUVVDAJHZIUVXBUVVDATUGUV
    XDUUWRUVXDTBAUVWGHZQJHZAJHZUUWRUVVDUVXFATUVUTPQABUIUHUVXGTUUYNHZUUWRUVXFYYQATUVXFBVWNYUPMZQJHZYY
    QUVXEUVXIQBUVXEVWIYUKMUVXIXQWVSPAVSVWIVWNYUKYUPVWQYUSVTULUHUVXJVWOYUQMYYQVWNYUPQBVSVWOWOYUQWTVWS
    YVAVTULULUHUVXHVWLYUNMUUWRWOWTATVSVWLVWEYUNYUGVXBYVDVTULZULULUKULUHUVXCUUWSIUVXAUUWRBSUGUUWSUUWP
    UUWTUKULZULUVXASTUVUQAJZHZBJHZUVWPUVXOUVXAUVXOUVXCUVXAUVXNUVXBBSUVXNUVXHIUVXBYYQATUGUVXHUUWRUVXK
    UKULUHUVXLULZUQUVWPUVXOUVUQABTSUIZUQULULULUPUPUVUSUVWRTSUVURURUQULULUSUTAUVUQXEOZBJKZEZUVUSXGOZW
    BWCUVXSWCWBCGZHZIZWCWBDGZHZIZMZIZUVYCUVYFFZOZWCWBUVXSGHZUVYIUVYJIZIZUVYJUVYHUVYMUVYCUVYFWDWEUVYJ
    UVYNUVYJVAVBVLUVYKWCWBUVXRAJZHZBJHZUVYLUVYQUVYKUVYQWCBUVYBHZIZBUVYEHZIZMZIZUVYRUVYTFZOZBJHZUVYKU
    VYPUWUEBWCUVYPWBUVXMHZWBXEAJZHZOUWUEUVUQXEAWBVCUWUGUWUCUWUIUWUDUWUGWBUUYNHZIUWUCYYQAWBUGUWUJUWUB
    UWUJWBUYPHZWBXWRHZMUWUBWOWTAWBVSUWUKUVYSUWULUWUAUWUKWBVUEHZIUVYSWNAWBUGUWUMUVYRABWBCUJZUKULUWULW
    BXXGHZIUWUAWSAWBUGUWUOUVYTABWBDUJZUKULVTULUKULUWUIUWUMUWUOFUWUDWNWSAWBWFUWUMUVYRUWUOUVYTUWUNUWUP
    WGULUSULUHUWUFWCUWUCBJHZWCUWUDBJHZOUVYKUWUCUWUDBWCVCUWUQUVYIUWURUVYJUWUQWCUWUBBJHZIUVYIUWUBBWCUG
    UWUSUVYHUWUSWCUVYSBJHZWCUWUABJHZMUVYHUVYSUWUABWCVSUWUTUVYDUWVAUVYGUWUTWCUVYRBJHZIUVYDUVYRBWCUGUW
    VBUVYCBWCUVYBUMZUKULUWVAWCUVYTBJHZIUVYGUVYTBWCUGUWVDUVYFBWCUVYEUMZUKULVTULUKULUWURUWVBUWVDFUVYJU
    VYRUVYTBWCWFUWVBUVYCUWVDUVYFUWVCUWVEWGULUSULULUQUVYLUVYQUVXRABWBWCUIUQULUTVDUVURXFVEZUVYAVFUVXTU
    VYAVFUVURXFVGUWVFUVXTUVYAUVYAUWVFTUVWPSTXFGHZOZSJKZEZUVXTTSUVURXFVHUWVJUFUCUWVIGHZUFJUDZUCJUDZUV
    XTUCUFUWVIURUWVMUFUCUVXSGHZUFJUDZUCJUDZUVXTUWVLUWVOUCUWVKUWVNUFUWVKUFUCUWVHTJHZSJHZUWVNUWVHTSUCU
    FUIUWVRUUVNUUNWXPFZOZUWVNUWVRUFUUYLIZUYMXWOFZOZSJHZUWVTUWVQUWWCSUFUWVQUCUVWPTJHZUCUWVGTJHZOUWWCU
    VWPUWVGTUCVCUWWEUWWAUWWFUWWBUWWEUCUVXOTJHZUWWAUVWPUVXOTUCUVXQUHUWWGUCUVXATJHZUWWAUVXOUVXATUCUVXP
    UHUWWHUCUUWPTJHZIUWWAUUWPTUCUGUWWIUUYLUWWIWUTYYBMUUYLUWCXUETUCVSWUTUYNYYBXWPWVBYYDVTULUKULULULUW
    WFUCSTUWUHHZBJHZTJHZUWWBUWVGUWWKTUCXEABTSUIUHUWWLUCUWBXUDFZTJHZUWWBUWWKUWWMTUCUWWKSVWDYUFFZBJHZU
    WWMUWWJUWWOBSUWWJVWTYVBFUWWOWNWSATWFVWTVWDYVBYUFVXAYVCWGULUHUWWPVXEYVGFUWWMVWDYUFBSWFVXEUWBYVGXU
    DVXFYVHWGULULUHUWWNWUQYXSFUWWBUWBXUDTUCWFWUQUYMYXSXWOWVAYYCWGULULULUSULUHUWWDUFUWWASJHZUFUWWBSJH
    ZOUWVTUWWAUWWBSUFVCUWWQUUVNUWWRUWVSUWWQUUYMIUUVNUUYLSUFUGUUYMUUVMUVUCUKULUWWRVUNXXPFUWVSUYMXWOSU
    FWFVUNUUNXXPWXPVUOXXQWGULUSULULUWVTUFUCUVYOHZBJHZUWVNUWWTUWVTUWWTUFUUYSIZVUAXXCFZOZBJHZUWVTUWWSU
    WXCBUFUWWSUCUVXMHZUCUWUHHZOUWXCUVUQXEAUCVCUWXEUWXAUWXFUWXBUWXEUUYOIUWXAYYQAUCUGUUYOUUYSUVUBUKULU
    WXFVUFXXHFUWXBWNWSAUCWFVUFVUAXXHXXCVUGXXIWGULUSULUHUWXDUFUWXABJHZUFUWXBBJHZOUWVTUWXAUWXBBUFVCUWX
    GUUVNUWXHUWVSUWXGUFUUYTHZIUUVNUUYSBUFUGUWXIUUVMUWXIWVLYYNMUUVMVUBXXDBUFVSWVLUUOYYNWXQWVNYYPVTULU
    KULUWXHWVKYYMFUWVSVUAXXCBUFWFWVKUUNYYMWXPWVMYYOWGULUSULULUQUWVNUWWTUVXRABUCUFUIUQULULULUPUPUVXTU
    WVPUCUFUVXSURUQULULULUVYAVIVJUTVKVLWHWIWI $.
$}

$( q11_43: PM *11.43, Vol. I (1910) p. 163; Lean PM.q11_43 at ind, ind. $)
${
  $d i j $.
  $d i p $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i x $.
  $d i y $.
  $d j p $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_43 $p |- ( ( ex2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) -> p ) ) ) ) <-> ( ( all2 ph2 ) -> p ) ) $=
    ( tap2 wap wi tlam tlam2 wex2 wall wex wall2 wb v.v q10_34 v.u wn df-ex bt-imp0 cv-bap0
    cv-bvac0 cv-imp cv-trans cv-neg cv-all0 cv-red0 cv-bneg0 cv-ball00 cv-bap2a cv-sym cv-eta0
    cv-refl cv-iff cv-mp q10_11_281 v.t v.i cv-cbv0 v.j cv-bl2 df-ex2 df-all2 qiffTrans )
    BCBDEZFZAGZCHZIZJZVEKZAGZBHZLZDMZAGZVHLZBHZLZVNNVJVNNOVRVMBODEZFZAGBHZLZVTKZAGZNOVRFZOVMFZNABVTP
    WCWFWEWGWCQVTFZAGZRZQHKZRZWFWCQWBFZRZQHKZRWLQWBSWOWKWNWJQWMWIWMQWABHFZQABHZFZGWIWAABQTWPWHWRABQV
    TUAABQUBZUCUDUEUFUEUDWFWLWFOQVHFZRZQHZKZRZBHZFZWLVQXDBOQVHSZUGXFOXCBHZFZRWLXCBOUHXIWKXIOXABHFZQH
    KWKXABOQUIXJWJQXJOWTBHFZRWJWTBOUHXKWIXKOQVEFZAGZBHFZWIWTXMBOWTQVFCHFZQACHZFZGXMVFACQTXOXLXQACQVE
    UAACQUBUCUDZUGXNOXLBHFZOWQFZGWIXLABOTXSWHXTABQODUJZABOUBZUCUDUDUEUDUFUDUEUDUDUKUDWEWHQHKZAGZWGWD
    YCAAQVTULZAUMZUCWGYDWGOVKBHFZXTGYDVKABOTYGYCXTAYGOXLQHZKZBHFZYCVKYIBOQVEULZUGYJXSQHKYCXLBOQUIXSW
    HQYAUFUDUDYBUCUDUKUDUNUOUPVSVJVNVNVSQVRFZRZQHZKZRZVJQVRSYPUQQVIEFZUQHZLZQHZLZVJYPURYTFZRZURHKZRZ
    UUAYOUUDYOUQURDEZFZAGZRZUQHKZRZRZURHKUUDYMUULQURURYNFURYLQHFZRUULYLQURUHUUMUUKUUMURUQQDEZFZAGZRZ
    UQHKZRZQHFZUUKYLUUSQURYLQXEFZUUSVQXDBQXGUGUVAQXHFZRUUSXCBQUHUVBUURUVBQUQVEFZAGZRZUQHKZBHFZUURXCU
    VFBQXAUVEQUQUQXBFUQWTQHFZRUVEWTQUQUHUVHUVDUVHUQXMQHFZUVDWTXMQUQXRUGUVIUQYHFZUQAQHZFZGUVDXLAQUQTU
    VJUVCUVLAQUQVEUAAQUQUBUCUDUDUEUDUSUGUVGQUVEBHFZUQHKUURUVEBQUQUIUVMUUQUQUVMQUVDBHFZRUUQUVDBQUHUVN
    UUPUVNQUVCBHFZWRGUUPUVCABQTUVOUUOWRABUQQDUJWSUCUDUEUDUFUDUDUEUDUDUGUUTURUURQHFZRUUKUURQURUHUVPUU
    JUVPURUUQQHFZUQHKUUJUUQQURUQUIUVQUUIUQUVQURUUPQHFZRUUIUUPQURUHUVRUUHUVRURUUOQHFZURUVKFZGUUHUUOAQ
    URTUVSUUGUVTAQUQURDUJAQURUBZUCUDUEUDUFUDUEUDUDUEUDUSUULUUCURUUKUUBUUKUTUUFFZAGZRZUTHZKZRZUUBUUJU
    WFUWFUUJUWDUUIUTUQUQUWEFUQUWCUTHFZRUUIUWCUTUQUHUWHUUHUWHUQUWBUTHFZUQAUTHFZGUUHUWBAUTUQTUWIUUGUWJ
    AUTUQUUFUAAUTUQUBUCUDUEUDUSUKUEUUBUWGUUBURURYRFZRZURHZKZRZQHFZUWGYSUWOQURURYRSUGUWPURUWNQHFZRUWG
    UWNQURUHUWQUWFUWQURUTUUNFZAGZRZUTHKZQHFZUWFUWNUXAQURUWLUWTURUTUTUWMFUTUWKURHFZRUWTUWKURUTUHUXCUW
    SUXCUTURUUNFZAGZURHFZUWSUWKUXEURUTUWKURUQQVGBHFZCHFZUQHFZUXEYQUXHUQURVGBCQUQVAUGUXIURUUPUQHFZUXE
    UXHUUPUQURUXHUQCUUNFZAGZCHFZUUPUXGUXLCUQUXGQVFBHFZWRGUXLVFABQTUXNUXKWRABCQDUJWSUCUDUGUXMUQUXKCHF
    ZUQXPFZGUUPUXKACUQTUXOUUOUXPACUQUUNUAACUQUBUCUDUDUGUXJURUUOUQHFZURAUQHFZGUXEUUOAUQURTUXQUXDUXRAU
    QURUUNUAAUQURUBUCUDUDUDUGUXFUTUXDURHFZUTAURHFZGUWSUXDAURUTTUXSUWRUXTAURUTUUNUAAURUTUBUCUDUDUEUDU
    SUGUXBURUWTQHFZUTHKUWFUWTQURUTUIUYAUWDUTUYAURUWSQHFZRUWDUWSQURUHUYBUWCUYBURUWRQHFZUVTGUWCUWRAQUR
    TUYCUWBUVTAQUTURDUJUWAUCUDUEUDUFUDUDUEUDUDUKUDUEUFUDUEUUAUUEURYTSUKUDVJUUAQUQVIVBUKUDUDVNUMUNUOB
    WDOHZFZAGZBHZLZUYDKZAGZNVNVPNABUYDPUYHVNUYJVPUYHQUYGFZRZQHKZRZVNQUYGSUYNQVMFZRZQHKZRZVNUYMUYQUYL
    UYPQUYKUYOUYFVLBQUYEVKAAUYEYIVKUYEBYCOHZFZYIWDYCOBYEUGUYTBWHOHFZQHKYIWHOBQUIVUAXLQOQBDUJUFUDUDVK
    YIYKUKUDYFUCUGUEUFUEVNUYRQVMSUKUDUDUYIVOAAUYIUYSKZVOWDYCOYEUFVOVUBOQDVCUKUDYFUCUNUOVD $.
$}

$( qall_or_perm: a lemma of the Lean repository; Lean PM.qall_or_perm at ind. $)
${
  $d p v $.
  $d p x $.
  $d ph v $.
  $d ph x $.
  $d v x $.
  qall_or_perm $p |- ( ( all ( \ x . ( ( ph x ) \/ p ) ) ) <-> ( ( all ph ) \/ p ) ) $=
    ( wap wo tlam wall v.v wb t4_31 cv-bor0 cv-bap0 cv-bvac0 cv-or cv-trans cv-sym cv-iff cv-mp
    q10_11_271 q10_2 qiffTrans )
    BCDZAEBFZGAUBEBFZGZCGZAEZHUCUDHCDZAEZAUHEZIHUCDZHUDDZIUHAJUIUKUJULUKUIUKHUBBFDZHABFDZEUIUBABHKUM
    UHUNABHCLZABHMZNOPULUJULUNUMEUJAUBBHKUNAUMUHUPUONOPQRSUEAUFEUGABCTAUFJUAUA $.
$}

$( q11_44: PM *11.44, Vol. I (1910) p. 163; Lean PM.q11_44 at ind, ind. $)
${
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_44 $p |- ( ( all2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) \/ p ) ) ) ) <-> ( ( all2 ph2 ) \/ p ) ) $=
    ( tap2 wap wo tlam tlam2 wall2 wall wb v.v qall_or_perm cv-bor0 cv-bap0 cv-bvac0 cv-or
    cv-trans cv-cbv0 cv-sym cv-ball00 cv-bap2a cv-all0 v.u cv-eta0 cv-refl cv-red0 cv-iff cv-mp
    q10_11_271 v.t cv-bl2 df-all2 qiffTrans )
    BCBDEZFZAGZCHZIZJZUPKZAGZBHZKZDJZAGZUSKZBHZKZVELVAVELMVIVDBMDEZFZAGZBHKZVKKZAGZLMVIFZMVDFZLABVKN
    VNVQVPVRVNCVKFZAGZCHZKZVQWBVNVTVMCBBWAFBVSCHFZBACHZFZGVMVSACBOWCVLWEACBVKPACBQRSTUAVQWBVQMURBHZF
    ZCHKWBURBMCUBWGVTCWGMUQBHZFZMABHZFZGVTUQABMOWIVSWKABCMDUCABMQZRSUDSUASVPUEVKFZUEHKZAGZVRVOWNAAUE
    VKUFZAUGZRVRWOVRMVBBHFZWKGWOVBABMOWRWNWKAWRMUEUPFZUEHKZBHFZWNVBWTBMUEUPUFZUHXAMWSBHFZUEHKWNWSBMU
    EUBXCWMUEBUEMDUCUDSSWLRSUASUIUJUKVJVAVEVEVJULUEUTEFZULHKZUEHKZVAVJCUEDEZFZAGZCHZKZUEHKXFVHXKBUEU
    EVIFUEWFFZCHZKXKURBUECUBXLXICXLUEWHFZUEWJFZGXIUQABUEOXNXHXOABCUEDUCABUEQRSZUDSTXKXEUEXKULXGFZAGZ
    ULHKXEXIXRCULULXJFZULXHCHFZULWDFZGXRXHACULOXTXQYAACULXGPACULQRSZTXRXDULXRULXMFZXDYCXRYCXSXRXLXIC
    ULXPUHYBSUAXDYCURBCUEULUMUASUDSUDSVAXFUEULUTUNUASVEUGUIUJBVOMHZFZAGZBHKZYDKZAGZLVEVGLABYDNYGVEYI
    VGYFVCBYEVBAAYEWTVBYEBWNMHZFZWTVOWNMBWPUHYKBWMMHFZUEHKWTWMMBUEUBYLWSUEMUEBDUCUDSSVBWTXBUASWQRUDY
    HVFAAYHYJKZVFVOWNMWPUDVFYMMUEDUNUASWQRUIUJUO $.
$}

$( q11_45: PM *11.45, Vol. I (1910) p. 164; Lean PM.q11_45 at ind, ind. $)
${
  $d i j $.
  $d i p $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j p $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_45 $p |- ( ( ex2 ( \ x . ( \ y . ( p /\ ( ( ph2 x ) y ) ) ) ) ) <-> ( p /\ ( ex2 ph2 ) ) ) $=
    ( tap2 wap wa tlam tlam2 wex2 wex wb v.v q10_35 v.u wn wall df-ex bt-and0 cv-bvac0 cv-bap0
    cv-and cv-trans cv-neg cv-all0 cv-red0 cv-bneg0 cv-ball00 cv-bap2a cv-sym cv-refl cv-iff
    cv-mp q10_11_281 v.t v.i cv-cbv0 v.j cv-bl2 df-ex2 qiffTrans )
    BACBDEZFZGZCHZIZJZAVBKZGZBHZKZADJZGZVEKZBHZKZVKLVGVKLMVOVJABMDEZFZGBHZKZAVQKZGZLMVOFZMVJFZLABVQN
    VTWCWBWDVTAOVQFZGZPZOHQZPZWCVTOVSFZPZOHQZPWIOVSRWLWHWKWGOWJWFWJOABHZFZOVRBHFZGWFAVRBOSWNAWOWEABO
    TZBOVQUAUBUCUDUEUDUCWCWIWCMOVEFZPZOHZQZPZBHZFZWIVNXABMOVERZUFXCMWTBHZFZPWIWTBMUGXFWHXFMWRBHFZOHQ
    WHWRBMOUHXGWGOXGMWQBHFZPWGWQBMUGXHWFXHMAOVBFZGZBHFZWFWQXJBMWQOACHZFZOVCCHFZGXJAVCCOSXMAXNXIACOTC
    OVBUAUBUCZUFXKMWMFZMXIBHFZGWFAXIBMSXPAXQWEABMTZBOMDUIZUBUCUCUDUCUEUCUDUCUCUJUCWBAWEPZOHZQZPZGZWD
    AAWAYCAUKZOVQRZUBWDYDWDXPMVHBHFZGYDAVHBMSXPAYGYCXRYGMXIPZOHQZPZBHFZYCVHYJBMOVBRZUFYKMYIBHFZPYCYI
    BMUGYMYBYMMYHBHFZOHQYBYHBMOUHYNXTOYNXQPXTXIBMUGXQWEXSUDUCUEUCUDUCUCUBUCUJUCULUMUNVPVGVKVKVPOVOFZ
    PZOHZQZPZVGOVORYSUOOVFEFZUOHZKZOHZKZVGYSUPUUCFZPZUPHQZPZUUDYRUUGYRAUOUPDEZFZGZPZUOHQZPZPZUPHQUUG
    YPUUOOUPUPYQFUPYOOHFZPUUOYOOUPUGUUPUUNUUPUPAUOODEZFZGZPZUOHQZPZOHFZUUNYOUVBOUPYOOXBFZUVBVNXABOXD
    UFUVDOXEFZPUVBWTBOUGUVEUVAUVEOAUOVBFZGZPZUOHQZBHFZUVAWTUVIBOWRUVHOUOUOWSFUOWQOHFZPUVHWQOUOUGUVKU
    VGUVKUOXJOHFZUVGWQXJOUOXOUFUVLUOAOHZFZUOXIOHFZGUVGAXIOUOSUVNAUVOUVFAOUOTOUOVBUAUBUCUCUDUCUQUFUVJ
    OUVHBHFZUOHQUVAUVHBOUOUHUVPUUTUOUVPOUVGBHFZPUUTUVGBOUGUVQUUSUVQWNOUVFBHFZGUUSAUVFBOSWNAUVRUURWPB
    UOODUIUBUCUDUCUEUCUCUDUCUCUFUVCUPUVAOHFZPUUNUVAOUPUGUVSUUMUVSUPUUTOHFZUOHQUUMUUTOUPUOUHUVTUULUOU
    VTUPUUSOHFZPUULUUSOUPUGUWAUUKUWAUPUVMFZUPUUROHFZGUUKAUUROUPSUWBAUWCUUJAOUPTZOUOUPDUIUBUCUDUCUEUC
    UDUCUCUDUCUQUUOUUFUPUUNUUEUUNAURUUIFZGZPZURHZQZPZUUEUUMUWIUWIUUMUWGUULURUOUOUWHFUOUWFURHFZPUULUW
    FURUOUGUWKUUKUWKUOAURHFZUOUWEURHFZGUUKAUWEURUOSUWLAUWMUUJAURUOTURUOUUIUAUBUCUDUCUQUJUDUUEUWJUUEU
    PUPUUAFZPZUPHZQZPZOHFZUWJUUBUWROUPUPUUARUFUWSUPUWQOHFZPUWJUWQOUPUGUWTUWIUWTUPAURUUQFZGZPZURHQZOH
    FZUWIUWQUXDOUPUWOUXCUPURURUWPFURUWNUPHFZPUXCUWNUPURUGUXFUXBUXFURAUPUUQFZGZUPHFZUXBUWNUXHUPURUWNU
    PUOOVDBHFZCHFZUOHFZUXHYTUXKUOUPVDBCOUOUSUFUXLUPUUSUOHFZUXHUXKUUSUOUPUXKUOACUUQFZGZCHFZUUSUXJUXOC
    UOUXJWNOVCBHFZGUXOAVCBOSWNAUXQUXNWPBCODUIUBUCUFUXPUOXLFZUOUXNCHFZGUUSAUXNCUOSUXRAUXSUURACUOTCUOU
    UQUAUBUCUCUFUXMUPAUOHFZUPUURUOHFZGUXHAUURUOUPSUXTAUYAUXGAUOUPTUOUPUUQUAZUBUCUCUCUFUXIURAUPHFZURU
    XGUPHFZGUXBAUXGUPURSUYCAUYDUXAAUPURTUPURUUQUAUBUCUCUDUCUQUFUXEUPUXCOHFZURHQUWIUXCOUPURUHUYEUWGUR
    UYEUPUXBOHFZPUWGUXBOUPUGUYFUWFUYFUWBUPUXAOHFZGUWFAUXAOUPSUWBAUYGUWEUWDOURUPDUIUBUCUDUCUEUCUCUDUC
    UCUJUCUDUEUCUDUUDUUHUPUUCRUJUCVGUUDOUOVFUTUJUCUCVKUKULUMABWAMHZFZGZBHZKZAUYHKZGZLVKVMLABUYHNUYLV
    KUYNVMUYLOUYKFZPZOHQZPZVKOUYKRUYROVJFZPZOHQZPZVKUYQVUAUYPUYTOUYOUYSUYJVIBOAAUYIVHYEUYIYJVHUYIBYC
    MHZFZYJWAYCMBYFUFVUDBYBMHZFZPYJYBMBUGVUFYIVUFBXTMHFZOHQYIXTMBOUHVUGYHOVUGBWEMHFZPYHWEMBUGVUHXIMO
    BDUIUDUCUEUCUDUCUCVHYJYLUJUCUBUFUDUEUDVKVUBOVJRUJUCUCAAUYMVLYEUYMOUYHFZPZOHZQZPZVLOUYHRVUMMUUQFM
    HZKZOHZKZVLVUMUOVUPFZPZUOHQZPZVUQVULVUTVULUPUODEFZPZUPHQZPZPZUOHQVUTVUJVVFOUOUOVUKFUOVUIOHFZPVVF
    VUIOUOUGVVGVVEVVGUOUURPZUOHZQZPZOHFZVVEVUIVVKOUOVUIOVUCFZVVKWAYCMOYFUFVVMOVUEFZPVVKYBMOUGVVNVVJV
    VNOUOVQFZPZUOHQZMHFZVVJYBVVQMOXTVVPOUOUOYAFUOWEOHFZPVVPWEOUOUGVVSVVOOUOVQUAUDUCUQUFVVROVVPMHFZUO
    HQVVJVVPMOUOUHVVTVVHUOVVTOVVOMHFZPVVHVVOMOUGVWAUURMUOODUIUDUCUEUCUCUDUCUCUFVVLUOVVJOHFZPVVEVVJOU
    OUGVWBVVDVWBUOUXGPZUPHQZOHFZVVDVVJVWDOUOVVHVWCUOUPUPVVIFUYAPVWCUURUOUPUGUYAUXGUYBUDUCUQUFVWEUOVW
    COHFZUPHQVVDVWCOUOUPUHVWFVVCUPVWFUOUXGOHFZPVVCUXGOUOUGVWGVVBOUPUODUIUDUCUEUCZUCUDUCUCUDUCUQVVFVU
    SUOVVEVURVURVVEVURUOUOVUNFZPZUOHZQZPZOHFZVVEVUOVWMOUOUOVUNRUFVWNUOVWLOHFZPVVEVWLOUOUGVWOVVDVWOVW
    EVVDVWLVWDOUOVWJVWCUOUPUPVWKFUPVWIUOHFZPVWCVWIUOUPUGVWPUXGVWPUYAUXGVWIUURUOUPMUOUUQUAUFUYBUCUDUC
    UQUFVWHUCUDUCUCUJUDUEUCUDVUQVVAUOVUPRUJUCVLVUQOMDUTUJUCUCUBULUMVA $.
$}

$( q11_46: PM *11.46, Vol. I (1910) p. 164; Lean PM.q11_46 at ind, ind. $)
${
  $d i j $.
  $d i p $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j p $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_46 $p |- ( ( ex2 ( \ x . ( \ y . ( p -> ( ( ph2 x ) y ) ) ) ) ) <-> ( p -> ( ex2 ph2 ) ) ) $=
    ( tap2 wap wi tlam tlam2 wex2 wex wb v.v q10_37 v.u wn wall df-ex bt-imp0 cv-bvac0 cv-bap0
    cv-imp cv-trans cv-neg cv-all0 cv-red0 cv-bneg0 cv-ball00 cv-bap2a cv-sym cv-refl cv-iff
    cv-mp q10_11_281 v.t v.i cv-cbv0 v.j cv-bl2 df-ex2 qiffTrans )
    BACBDEZFZGZCHZIZJZAVBKZGZBHZKZADJZGZVEKZBHZKZVKLVGVKLMVOVJABMDEZFZGBHZKZAVQKZGZLMVOFZMVJFZLABVQN
    VTWCWBWDVTAOVQFZGZPZOHQZPZWCVTOVSFZPZOHQZPWIOVSRWLWHWKWGOWJWFWJOABHZFZOVRBHFZGWFAVRBOSWNAWOWEABO
    TZBOVQUAUBUCUDUEUDUCWCWIWCMOVEFZPZOHZQZPZBHZFZWIVNXABMOVERZUFXCMWTBHZFZPWIWTBMUGXFWHXFMWRBHFZOHQ
    WHWRBMOUHXGWGOXGMWQBHFZPWGWQBMUGXHWFXHMAOVBFZGZBHFZWFWQXJBMWQOACHZFZOVCCHFZGXJAVCCOSXMAXNXIACOTC
    OVBUAUBUCZUFXKMWMFZMXIBHFZGWFAXIBMSXPAXQWEABMTZBOMDUIZUBUCUCUDUCUEUCUDUCUCUJUCWBAWEPZOHZQZPZGZWD
    AAWAYCAUKZOVQRZUBWDYDWDXPMVHBHFZGYDAVHBMSXPAYGYCXRYGMXIPZOHQZPZBHFZYCVHYJBMOVBRZUFYKMYIBHFZPYCYI
    BMUGYMYBYMMYHBHFZOHQYBYHBMOUHYNXTOYNXQPXTXIBMUGXQWEXSUDUCUEUCUDUCUCUBUCUJUCULUMUNVPVGVKVKVPOVOFZ
    PZOHZQZPZVGOVORYSUOOVFEFZUOHZKZOHZKZVGYSUPUUCFZPZUPHQZPZUUDYRUUGYRAUOUPDEZFZGZPZUOHQZPZPZUPHQUUG
    YPUUOOUPUPYQFUPYOOHFZPUUOYOOUPUGUUPUUNUUPUPAUOODEZFZGZPZUOHQZPZOHFZUUNYOUVBOUPYOOXBFZUVBVNXABOXD
    UFUVDOXEFZPUVBWTBOUGUVEUVAUVEOAUOVBFZGZPZUOHQZBHFZUVAWTUVIBOWRUVHOUOUOWSFUOWQOHFZPUVHWQOUOUGUVKU
    VGUVKUOXJOHFZUVGWQXJOUOXOUFUVLUOAOHZFZUOXIOHFZGUVGAXIOUOSUVNAUVOUVFAOUOTOUOVBUAUBUCUCUDUCUQUFUVJ
    OUVHBHFZUOHQUVAUVHBOUOUHUVPUUTUOUVPOUVGBHFZPUUTUVGBOUGUVQUUSUVQWNOUVFBHFZGUUSAUVFBOSWNAUVRUURWPB
    UOODUIUBUCUDUCUEUCUCUDUCUCUFUVCUPUVAOHFZPUUNUVAOUPUGUVSUUMUVSUPUUTOHFZUOHQUUMUUTOUPUOUHUVTUULUOU
    VTUPUUSOHFZPUULUUSOUPUGUWAUUKUWAUPUVMFZUPUUROHFZGUUKAUUROUPSUWBAUWCUUJAOUPTZOUOUPDUIUBUCUDUCUEUC
    UDUCUCUDUCUQUUOUUFUPUUNUUEUUNAURUUIFZGZPZURHZQZPZUUEUUMUWIUWIUUMUWGUULURUOUOUWHFUOUWFURHFZPUULUW
    FURUOUGUWKUUKUWKUOAURHFZUOUWEURHFZGUUKAUWEURUOSUWLAUWMUUJAURUOTURUOUUIUAUBUCUDUCUQUJUDUUEUWJUUEU
    PUPUUAFZPZUPHZQZPZOHFZUWJUUBUWROUPUPUUARUFUWSUPUWQOHFZPUWJUWQOUPUGUWTUWIUWTUPAURUUQFZGZPZURHQZOH
    FZUWIUWQUXDOUPUWOUXCUPURURUWPFURUWNUPHFZPUXCUWNUPURUGUXFUXBUXFURAUPUUQFZGZUPHFZUXBUWNUXHUPURUWNU
    PUOOVDBHFZCHFZUOHFZUXHYTUXKUOUPVDBCOUOUSUFUXLUPUUSUOHFZUXHUXKUUSUOUPUXKUOACUUQFZGZCHFZUUSUXJUXOC
    UOUXJWNOVCBHFZGUXOAVCBOSWNAUXQUXNWPBCODUIUBUCUFUXPUOXLFZUOUXNCHFZGUUSAUXNCUOSUXRAUXSUURACUOTCUOU
    UQUAUBUCUCUFUXMUPAUOHFZUPUURUOHFZGUXHAUURUOUPSUXTAUYAUXGAUOUPTUOUPUUQUAZUBUCUCUCUFUXIURAUPHFZURU
    XGUPHFZGUXBAUXGUPURSUYCAUYDUXAAUPURTUPURUUQUAUBUCUCUDUCUQUFUXEUPUXCOHFZURHQUWIUXCOUPURUHUYEUWGUR
    UYEUPUXBOHFZPUWGUXBOUPUGUYFUWFUYFUWBUPUXAOHFZGUWFAUXAOUPSUWBAUYGUWEUWDOURUPDUIUBUCUDUCUEUCUCUDUC
    UCUJUCUDUEUCUDUUDUUHUPUUCRUJUCVGUUDOUOVFUTUJUCUCVKUKULUMABWAMHZFZGZBHZKZAUYHKZGZLVKVMLABUYHNUYLV
    KUYNVMUYLOUYKFZPZOHQZPZVKOUYKRUYROVJFZPZOHQZPZVKUYQVUAUYPUYTOUYOUYSUYJVIBOAAUYIVHYEUYIYJVHUYIBYC
    MHZFZYJWAYCMBYFUFVUDBYBMHZFZPYJYBMBUGVUFYIVUFBXTMHFZOHQYIXTMBOUHVUGYHOVUGBWEMHFZPYHWEMBUGVUHXIMO
    BDUIUDUCUEUCUDUCUCVHYJYLUJUCUBUFUDUEUDVKVUBOVJRUJUCUCAAUYMVLYEUYMOUYHFZPZOHZQZPZVLOUYHRVUMMUUQFM
    HZKZOHZKZVLVUMUOVUPFZPZUOHQZPZVUQVULVUTVULUPUODEFZPZUPHQZPZPZUOHQVUTVUJVVFOUOUOVUKFUOVUIOHFZPVVF
    VUIOUOUGVVGVVEVVGUOUURPZUOHZQZPZOHFZVVEVUIVVKOUOVUIOVUCFZVVKWAYCMOYFUFVVMOVUEFZPVVKYBMOUGVVNVVJV
    VNOUOVQFZPZUOHQZMHFZVVJYBVVQMOXTVVPOUOUOYAFUOWEOHFZPVVPWEOUOUGVVSVVOOUOVQUAUDUCUQUFVVROVVPMHFZUO
    HQVVJVVPMOUOUHVVTVVHUOVVTOVVOMHFZPVVHVVOMOUGVWAUURMUOODUIUDUCUEUCUCUDUCUCUFVVLUOVVJOHFZPVVEVVJOU
    OUGVWBVVDVWBUOUXGPZUPHQZOHFZVVDVVJVWDOUOVVHVWCUOUPUPVVIFUYAPVWCUURUOUPUGUYAUXGUYBUDUCUQUFVWEUOVW
    COHFZUPHQVVDVWCOUOUPUHVWFVVCUPVWFUOUXGOHFZPVVCUXGOUOUGVWGVVBOUPUODUIUDUCUEUCZUCUDUCUCUDUCUQVVFVU
    SUOVVEVURVURVVEVURUOUOVUNFZPZUOHZQZPZOHFZVVEVUOVWMOUOUOVUNRUFVWNUOVWLOHFZPVVEVWLOUOUGVWOVVDVWOVW
    EVVDVWLVWDOUOVWJVWCUOUPUPVWKFUPVWIUOHFZPVWCVWIUOUPUGVWPUXGVWPUYAUXGVWIUURUOUPMUOUUQUAUFUYBUCUDUC
    UQUFVWHUCUDUCUCUJUDUEUCUDVUQVVAUOVUPRUJUCVLVUQOMDUTUJUCUCUBULUMVA $.
$}

$( qall_and_perm: a lemma of the Lean repository; Lean PM.qall_and_perm at ind. $)
${
  $d p v $.
  $d p x $.
  $d ph v $.
  $d ph x $.
  $d v x $.
  qall_and_perm $p |- ( ( all ( \ x . ( p /\ ( ph x ) ) ) ) <-> ( p /\ ( all ph ) ) ) $=
    ( wap wa tlam wall v.v wb t4_3 bt-and0 cv-bvac0 cv-bap0 cv-and cv-trans cv-sym cv-iff cv-mp
    q10_11_271 q10_33 qiffTrans )
    ABCDZEBFZGUBAEBFZGZACGZEZHUCUDAHCDZEZUHAEZIHUCDZHUDDZIAUHJUIUKUJULUKUIUKHABFDZHUBBFDZEUIAUBBHKUM
    AUNUHABHLZBHCMZNOPULUJULUNUMEUJUBABHKUNUHUMAUPUONOPQRSUEUFAEUGABCTUFAJUAUA $.
$}

$( q11_47: PM *11.47, Vol. I (1910) p. 164; Lean PM.q11_47 at ind, ind. $)
${
  $d p t $.
  $d p u $.
  $d p v $.
  $d p x $.
  $d p y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_47 $p |- ( ( all2 ( \ x . ( \ y . ( p /\ ( ( ph2 x ) y ) ) ) ) ) <-> ( p /\ ( all2 ph2 ) ) ) $=
    ( tap2 wap wa tlam tlam2 wall2 wall wb v.v qall_and_perm bt-and0 cv-bvac0 cv-bap0 cv-and
    cv-trans cv-cbv0 cv-sym cv-ball00 cv-bap2a cv-all0 v.u cv-refl cv-eta0 cv-red0 cv-iff cv-mp
    q10_11_271 v.t cv-bl2 df-all2 qiffTrans )
    BACBDEZFZGZCHZIZJZAUPKZGZBHZKZADJZGZUSKZBHZKZVELVAVELMVIVDABMDEZFZGZBHKZAVKKZGZLMVIFZMVDFZLABVKN
    VNVQVPVRVNACVKFZGZCHZKZVQWBVNVTVMCBBWAFBACHZFZBVSCHFZGVMAVSCBOWDAWEVLACBPCBVKQRSTUAVQWBVQMURBHZF
    ZCHKWBURBMCUBWGVTCWGMABHZFZMUQBHZFZGVTAUQBMOWIAWKVSABMPZBCMDUCRSUDSUASVPAUEVKFZUEHKZGZVRAAVOWNAU
    FZUEVKUGZRVRWOVRWIMVBBHFZGWOAVBBMOWIAWRWNWLWRMUEUPFZUEHKZBHFZWNVBWTBMUEUPUGZUHXAMWSBHFZUEHKWNWSB
    MUEUBXCWMUEBUEMDUCUDSSRSUASUIUJUKVJVAVEVEVJULUEUTEFZULHKZUEHKZVAVJACUEDEZFZGZCHZKZUEHKXFVHXKBUEU
    EVIFUEWFFZCHZKXKURBUECUBXLXICXLUEWHFZUEWJFZGXIAUQBUEOXNAXOXHABUEPBCUEDUCRSZUDSTXKXEUEXKAULXGFZGZ
    ULHKXEXIXRCULULXJFZULWCFZULXHCHFZGXRAXHCULOXTAYAXQACULPCULXGQRSZTXRXDULXRULXMFZXDYCXRYCXSXRXLXIC
    ULXPUHYBSUAXDYCURBCUEULUMUASUDSUDSVAXFUEULUTUNUASVEUFUIUJABVOMHZFZGZBHKZAYDKZGZLVEVGLABYDNYGVEYI
    VGYFVCBAAYEVBWPYEWTVBYEBWNMHZFZWTVOWNMBWQUHYKBWMMHFZUEHKWTWMMBUEUBYLWSUEMUEBDUCUDSSVBWTXBUASRUDA
    AYHVFWPYHYJKZVFVOWNMWQUDVFYMMUEDUNUASRUIUJUO $.
$}

$( q11_5: PM *11.5, Vol. I (1910) p. 164; Lean PM.q11_5 at ind, ind. $)
${
  $d i j $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i x $.
  $d i y $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_5 $p |- ( ( ( ex ( \ x . -. ( all ( ph2 x ) ) ) ) <-> -. ( all2 ph2 ) ) /\ ( -. ( all2 ph2 ) <-> ( ex2 ( \ x . ( \ y . -. ( ( ph2 x ) y ) ) ) ) ) ) $=
    ( tap2 wall wn tlam wex wall2 wb wap tlam2 wex2 v.v q10_253 v.u cv-eta0 cv-all0 df-all2
    cv-sym cv-trans cv-neg df-ex cv-red0 cv-ball00 cv-bap2a cv-iff cv-mp qiffSymm cv-bneg0
    cv-bap0 q10_11_281 cv-refl v.t v.i cv-cbv0 v.j cv-bl2 df-ex2 qiffTrans qandI )
    ACDZEZFZAGZHZCIZFZJVHABVBKZFZBGZLZMZJVHVFNCDZEZNGZEZFZAVPKZFZAGZHZJVHVFJAVPOVRVHWBVFVQVGVQPVNKZP
    GEZNGZEZVGVOWDNPVNQZRVGWFNPCSTUAUBWBPWAKZFZPGEZFZVFPWAUCWKPVEKZFZPGEZFZVFWJWNWIWMPWHWLVTVDAPVSVC
    VSPVBKZPGZEZVCVSAWEKZWRVOWDNAWGUDWSAWCNGKZPGEWRWCNAPUEWTWPPNPACUFRUAUAVCWRPVBQZTUAUBUDUBRUBVFWOP
    VEUCTUAUAUGUHUIZVHVFVMVFVHXBUIVFVKHZAGZHZJVFVMJNVEXDVOFZAVNKZFAGZHZJNVEKZNXDKZJAVNOXFXJXIXKXFWDF
    ZXJVOWDWGUBXJXLXJNVCAGKZFXLVCANUJXMWDXMNWRAGKZWDVCWRANXAUDXNNWPAGKZPGEWDWPANPUEXOWCPAPNCUFZRUAUA
    UBUATUAXIWCFZFZPGEZFZXKXIPXHKZFZPGEZFXTPXHUCYCXSYBXRPYAXQYAPXGAGKZFXQXGAPUJYDWCAPVNUKUBUAUBRUBUA
    XKXTXKNPVKKZFZPGZEZFZAGZKZXTXCYIANPVKUCZUDYKNYHAGZKZFXTYHANUJYNXSYNNYFAGKZPGEXSYFANPUEYOXRPYONYE
    AGKZFXRYEANUJYPXQYPNWPFZAGKZXQYEYQANYEPVIBGKZFYQVIBPUJYSWPBPVBUKUBUAZUDYRXOFXQWPANUJXOWCXPUBUAUA
    UBUARUAUBUAUATUAUGUHULVFVFXEVMVFUMXEPXDKZFZPGZEZFZVMPXDUCUUEUNPVLDKZUNGZHZPGZHZVMUUEUOUUIKZFZUOG
    EZFZUUJUUDUUMUUDUNUOCDZKZFZFZUNGEZFZFZUOGEUUMUUBUVAPUOUOUUCKUOUUAPGKZFUVAUUAPUOUJUVBUUTUVBUOUNPC
    DZKZFZFZUNGEZFZPGKZUUTUUAUVHPUOUUAPYJKZUVHXCYIAPYLUDUVJPYMKZFUVHYHAPUJUVKUVGUVKPUNVBKZFZFZUNGEZA
    GKZUVGYHUVOAPYFUVNPUNUNYGKUNYEPGKZFUVNYEPUNUJUVQUVMUVQUNYQPGKZUVMYEYQPUNYTUDUVRUNWQKZFUVMWPPUNUJ
    UVSUVLPUNVBUKUBUAUAUBUAUPUDUVPPUVNAGKZUNGEUVGUVNAPUNUEUVTUVFUNUVTPUVMAGKZFUVFUVMAPUJUWAUVEUWAPUV
    LAGKZFUVEUVLAPUJUWBUVDAUNPCUFUBUAUBUARUAUAUBUAUAUDUVIUOUVGPGKZFUUTUVGPUOUJUWCUUSUWCUOUVFPGKZUNGE
    UUSUVFPUOUNUEUWDUURUNUWDUOUVEPGKZFUURUVEPUOUJUWEUUQUWEUOUVDPGKZFUUQUVDPUOUJUWFUUPPUNUOCUFUBUAUBU
    ARUAUBUAUAUBUAUPUVAUULUOUUTUUKUUTUQUUOKZFZFZUQGZEZFZUUKUUSUWKUWKUUSUWIUURUQUNUNUWJKUNUWHUQGKZFUU
    RUWHUQUNUJUWMUUQUWMUNUWGUQGKZFUUQUWGUQUNUJUWNUUPUQUNUUOUKUBUAUBUAUPTUBUUKUWLUUKUOUOUUGKZFZUOGZEZ
    FZPGKZUWLUUHUWSPUOUOUUGUCUDUWTUOUWRPGKZFUWLUWRPUOUJUXAUWKUXAUOUQUVCKZFZFZUQGEZPGKZUWKUWRUXEPUOUW
    PUXDUOUQUQUWQKUQUWOUOGKZFUXDUWOUOUQUJUXGUXCUXGUQUOUVCKZFZUOGKZUXCUWOUXIUOUQUWOUOUNPVJAGKZBGKZUNG
    KZUXIUUFUXLUNUOVJABPUNURUDUXMUOUVEUNGKZUXIUXLUVEUNUOUXLUNBUVCKZFZBGKZUVEUXKUXPBUNUXKPVIAGKZFUXPV
    IAPUJUXRUXOABPCUFUBUAUDUXQUNUXOBGKZFUVEUXOBUNUJUXSUVDBUNUVCUKUBUAUAUDUXNUOUVDUNGKZFUXIUVDUNUOUJU
    XTUXHUNUOUVCUKUBUAUAUAUDUXJUQUXHUOGKZFUXCUXHUOUQUJUYAUXBUOUQUVCUKUBUAUAUBUAUPUDUXFUOUXDPGKZUQGEU
    WKUXDPUOUQUEUYBUWIUQUYBUOUXCPGKZFUWIUXCPUOUJUYCUWHUYCUOUXBPGKZFUWHUXBPUOUJUYDUWGPUQUOCUFUBUAUBUA
    RUAUAUBUAUATUAUBRUAUBUUJUUNUOUUIUCTUAVMUUJPUNVLUSTUAUAUGUHUTVA $.
$}

$( q11_51: PM *11.51, Vol. I (1910) p. 164; Lean PM.q11_51 at ind, ind. $)
${
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_51 $p |- ( ( ex ( \ x . ( all ( ph2 x ) ) ) ) <-> -. ( all ( \ x . ( ex ( \ y . -. ( ( ph2 x ) y ) ) ) ) ) ) $=
    ( tap2 wall tlam wex wn wap v.v wb qex_transp v.u df-ex v.t cv-eta0 cv-red0 cv-ball00
    cv-bap2a cv-all0 cv-trans cv-sym cv-neg cv-iff cv-mp q10_253 cv-bneg0 cv-bap0 q10_11_271
    qiffNeg qiffTrans )
    ACDZEZAFZGZUMHZAFZEZHZBULIZHBFZGZAFZEZHJCDZEZJFZGZAVGIZHZAFEZHZKUOUSKAVGLVHUOVLUSVHMVGIZHZMFEZHZ
    UOMVGNVPMUNIZHZMFEZHZUOVOVSVNVRMVMVQVMOMCDIZOFEZVQVMMOVEIZOFEZJFIZWBVFWDJMOVEPQWEMWCJFIZOFEWBWCJ
    MORWFWAOJOMCSTUAUAVQWBVQMOULIZOFEZAFIZWBUMWHAMOULPQWIMWGAFIZOFEWBWGAMORWJWAOAOMCSTUAUAUBUAUCTUCU
    OVTMUNNUBUAUAVKURVJUPAVIUMVIMULIZMFEZUMVIAMVEIZMFEZJFIZWLVFWNJAMVEPZQWOAWMJFIZMFEWLWMJAMRWQWKMJM
    ACSTUAUAUMWLMULPZUBUAUCTUCUDUEURVDJUQVCVFHZAVEIZHAFZGZKJUQIZJVCIZKAVEUFWSXCXBXDWSWNHZXCVFWNWPUCX
    CXEXCJUNIZHXEUMAJUGXFWNXFJWLAFIZWNUMWLAJWRQXGJWKAFIZMFEWNWKAJMRXHWMMAMJCSZTUAUAUCUAUBUAXBWMHZHZM
    FEZHZXDXBMXAIZHZMFEZHXMMXANXPXLXOXKMXNXJXNMWTAFIZHXJWTAMUGXQWMAMVEUHUCUAUCTUCUAXDXMXDJMVAIZHZMFE
    ZHZAFIZXMVBYAAJMVANQYBJXTAFIZHXMXTAJUGYCXLYCJXSAFIZMFEXLXSAJMRYDXKMYDJXRAFIZHXKXRAJUGYEXJYEJWKHZ
    AFIZXJXRYFAJXRMUTBFIZHYFUTBMUGYHWKBMULUHUCUAQYGXHHXJWKAJUGXHWMXIUCUAUAUCUATUAUCUAUAUBUAUDUEUIUJU
    K $.
$}

$( q11_52: PM *11.52, Vol. I (1910) p. 164; Lean PM.q11_52 at ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 w $.
  $d ps2 x $.
  $d ps2 y $.
  $d ps2 z $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_52 $p |- ( ( ex2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ ( ( ps2 x ) y ) ) ) ) ) <-> -. ( fimp2 ph2 ( \ x . ( \ y . -. ( ( ps2 x ) y ) ) ) ) ) $=
    ( tap2 wap wa tlam tlam2 wex2 wn wall2 wfimp2 v.u v.v wb q11_22 v.i v.t wex df-ex2 v.j wall
    df-ex v.k cv-bneg0 cv-red0 cv-bl2 bt-and0 cv-bap2a cv-and cv-trans cv-bap0 cv-neg cv-cbv0
    cv-ball00 cv-all0 cv-sym df-all2 cv-iff cv-mp wi v.z v.w wo t4_51 t4_62 qiffSymm qiffTrans
    bt-iff0 bt-imp0 cv-imp q11_11 wfiff2 q11_33 df-fiff2 cv-refl ax-mp df-fimp2 qiffNeg )
    ABACEZFZBADEZFZGZBHIZJZAWEKZBHIZLZKZCAWDKZBHIZMZKNONCEFZONDEFZGZOHIZJZABAWREFZKZBHIZLZKZPWGWKPAB
    WRQWSWGXDWKWSRSWREFZRHZTZSHZTZWGSRWRUAXIUBXHFZKZUBHZUCZKZWGUBXHUDXNSUBWFEFZSHZTZUBHZTZWGXNRXRFZK
    ZRHZUCZKZXSXMYCXMSUECEFZSUEDEFZGZKZSHUCZKZKZUEHUCZYCXKYKUBUEUEXLFUEXJUBHFZKYKXJUBUEUFYMYJYMUEUEU
    BCEZFZUEUBDEZFZGZKZUEHZUCZKZUBHFZYJXJUUBUBUEXJUBUBXFFZKZUBHZUCZKZSHFZUUBXGUUHSUBUBXFUDUGUUIUBUUG
    SHFZKUUBUUGSUBUFUUJUUAUUJUBUESCEZFZUESDEZFZGZKZUEHUCZSHFZUUAUUGUUQSUBUUEUUPUBUEUEUUFFUEUUDUBHFZK
    UUPUUDUBUEUFUUSUUOUUSUEUBUUKFZUBUUMFZGZUBHFZUUOUUDUVBUBUEUUDUBRSWQNHZFZOHFZRHFZUVBXEUVFRUBWQNOSR
    UHUGUVGUBRUUKFZRUUMFZGZRHFZUVBUVFUVJRUBUVFROUUKFZOUUMFZGZOHFZUVJUVEUVNORUVESWONHZFZSWPNHZFZGUVNW
    OWPNSUIUVQUVLUVSUVMNOSCUJNOSDUJUKULUGUVORUVLOHFZRUVMOHFZGUVJUVLUVMORUIUVTUVHUWAUVIORUUKUMORUUMUM
    UKULULUGUVKUBUVHRHFZUBUVIRHFZGUVBUVHUVIRUBUIUWBUUTUWCUVARUBUUKUMRUBUUMUMUKULULULUGUVCUEUUTUBHFZU
    EUVAUBHFZGUUOUUTUVAUBUEUIUWDUULUWEUUNUBUEUUKUMUBUEUUMUMUKULULUNULUOUGUURUBUUPSHFZUEHUCUUAUUPSUBU
    EUPUWFYSUEUWFUBUUOSHFZKYSUUOSUBUFUWGYRUWGUBUULSHFZUBUUNSHFZGYRUULUUNSUBUIUWHYOUWIYQSUEUBCUJSUEUB
    DUJUKULUNULUQULULUNULULUGUUCUEUUAUBHZFZKYJUUAUBUEUFUWKYIUWKUESYNFZSYPFZGZKZSHUCZUBHFZYIUUAUWPUBU
    EYSUWOUESSYTFSYRUEHFZKUWOYRUESUFUWRUWNUWRSYOUEHFZSYQUEHFZGUWNYOYQUESUIUWSUWLUWTUWMUESYNUMUESYPUM
    UKULUNULUOUGUWQUEUWOUBHFZSHUCYIUWOUBUESUPUXAYHSUXAUEUWNUBHFZKYHUWNUBUEUFUXBYGUXBUEUWLUBHFZUEUWMU
    BHFZGYGUWLUWMUBUEUIUXCYEUXDYFUBSUECUJUBSUEDUJUKULUNULUQULULUNULULUNULUOYCYLYAYKRUEUEYBFUEXTRHFZK
    YKXTRUEUFUXEYJUXEUEUERCEZFZUERDEZFZGZKZUEHZUCZKZRHFZYJXTUXNRUEXTRRXPFZKZRHZUCZKZUBHFZUXNXQUXTUBR
    RXPUDUGUYARUXSUBHFZKUXNUXSUBRUFUYBUXMUYBRUWJFZUXMUXSUUAUBRUXQYSRUEUEUXRFUEUXPRHFZKYSUXPRUEUFUYDY
    RUYDUERYNFZRYPFZGZRHFZYRUXPUYGRUEUXPRSUBWEAHZFZBHFZSHFZUYGXOUYKSRWEABUBSUHUGUYLRUWNSHFZUYGUYKUWN
    SRUYKSBYNFZBYPFZGZBHFZUWNUYJUYPBSUYJUBWBAHZFZUBWDAHZFZGUYPWBWDAUBUIUYSUYNVUAUYOABUBCUJABUBDUJUKU
    LUGUYQSUYNBHFZSUYOBHFZGUWNUYNUYOBSUIVUBUWLVUCUWMBSYNUMBSYPUMUKULULUGUYMRUWLSHFZRUWMSHFZGUYGUWLUW
    MSRUIVUDUYEVUEUYFSRYNUMSRYPUMUKULULULUGUYHUEUYERHFZUEUYFRHFZGYRUYEUYFRUEUIVUFYOVUGYQRUEYNUMZRUEY
    PUMZUKULULUNULUOUGUYCRYSUBHFZUEHUCUXMYSUBRUEUPVUJUXKUEVUJRYRUBHFZKUXKYRUBRUFVUKUXJVUKRYOUBHFZRYQ
    UBHFZGUXJYOYQUBRUIVULUXGVUMUXIUBUERCUJUBUERDUJUKULUNULUQULULUNULULUGUXOUEUXMRHFZKYJUXMRUEUFVUNYI
    VUNUESUXFFZSUXHFZGZKZSHUCZRHFZYIUXMVUSRUEUXKVURUESSUXLFSUXJUEHFZKVURUXJUESUFVVAVUQVVASUXGUEHFZSU
    XIUEHFZGVUQUXGUXIUESUIVVBVUOVVCVUPUESUXFUMUESUXHUMUKULUNULUOUGVUTUEVURRHFZSHUCYIVURRUESUPVVDYHSV
    VDUEVUQRHFZKYHVUQRUEUFVVEYGVVEUEVUORHFZUEVUPRHFZGYGVUOVUPRUEUIVVFYEVVGYFRSUECUJRSUEDUJUKULUNULUQ
    ULULUNULULUNULUOURULUNXSYDRXRUDURULWGXSUBSWFUAURULULULXCWJXCRSXBEFZRHUCZSHUCZWJSRXBUSVVJRSWIEFZR
    HUCZSHUCZWJVVIVVLSVVHVVKRVVHRSXAAHFZBHFZVVKXAABSRUHVVOUVJKZVVKVVORBUUKFZBUUMFZGZKZBHFZVVPVVNVVTB
    RVVNSWTAHFZKVVTWTASUFVWBVVSVWBSBAUVDFZOHFZAHFZVVSWTVWDASWQNOABUHUGVWESUYIFZVVSVWDWEASVWDBOWAFZOW
    CFZGZOHFZWEVWCVWIOBVWCAUVPFZAUVRFZGVWIWOWPNAUIVWKVWGVWLVWHNOACUJNOADUJUKULUGVWJBVWGOHFZBVWHOHFZG
    WEVWGVWHOBUIVWMWBVWNWDOBWAUMOBWCUMUKULULUGVWFSUYRFZSUYTFZGVVSWBWDASUIVWOVVQVWPVVRABSCUJZABSDUJZU
    KULZULULUNULUGVWARVVSBHFZKVVPVVSBRUFVWTUVJVWTRVVQBHFZRVVRBHFZGUVJVVQVVRBRUIVXAUVHVXBUVIBRUUKUMZB
    RUUMUMZUKULUNULZULVVPRSWHAHZFZBHFZVVKVXHVVPVXHVWAVVPVXGVVTBRVXGVWFKVVTWEASUFVWFVVSVWSUNULUGVXEUL
    URVVKVXHWHABSRUHURULULULUQUQWJVVMSRWIUSURULULUNUTVAWJWNWJAWBWLVBZBHIZLZPZWJWNPVCVDVCCEZFZVDVCDEZ
    FZGZKZVXNVXPKZVBZPZVDHIZLZVXLONVYBNOCEZFZNODEZFZGZKZVYEVYGKZVBZPZNOVYBEFZVYIVYEKVYJVEZVYKVYEVYGV
    FVYKVYNVYEVYGVGVHVIVYLNOVYAVCHZFZVDHFZVYMVYQVYLVYQNVDVYDFZVDVYFFZGZKZVYRVYSKZVBZPZVDHFZVYLVYPWUD
    VDNVYPOVXRVCHZFZOVXTVCHZFZPWUDVXRVXTVCOVJWUGWUAWUIWUCWUGOVXQVCHZFZKWUAVXQVCOUFWUKVYTWUKOVXNVCHZF
    ZOVXPVCHZFZGVYTVXNVXPVCOUIWUMVYRWUOVYSVCVDOCUJZVCVDODUJZUKULUNULWUIWUMOVXSVCHZFZVBWUCVXNVXSVCOVK
    WUMVYRWUSWUBWUPWUSWUOKWUBVXPVCOUFWUOVYSWUQUNULVLULUTULUGWUENWUAVDHFZNWUCVDHFZPVYLWUAWUCVDNVJWUTV
    YIWVAVYKWUTNVYTVDHFZKVYIVYTVDNUFWVBVYHWVBNVYRVDHFZNVYSVDHFZGVYHVYRVYSVDNUIWVCVYEWVDVYGVDNVYDUMZV
    DNVYFUMZUKULUNULWVAWVCNWUBVDHFZVBVYKVYRWUBVDNVKWVCVYEWVGVYJWVEWVGWVDKVYJVYSVDNUFWVDVYGWVFUNULVLU
    LUTULULURVYMVYQVYAVCVDONUHURULVAVMWIVXJVNZVXLVBVYCVXLVBWIVXJVOWVHVYCVXLVXLWVHVCVDVCWIEFZVDVCVXJE
    FZPZVDHIZLZVYCVCVDWIVXJVPWVMRSWVLEFZRHUCZSHUCZVYCSRWVLUSWVPRSVYBEFZRHUCZSHUCZVYCWVOWVRSWVNWVQRWV
    NRSWVKVCHFZVDHFZWVQWVKVCVDSRUHWWAVVPUVHUVIKZVBZPZWVQWWARVDUUKFZVDUUMFZGZKZWWEWWFKZVBZPZVDHFZWWDW
    VTWWKVDRWVTSWVIVCHFZSWVJVCHFZPWWKWVIWVJVCSVJWWMWWHWWNWWJWWMSVDVCVXFFZBHFZVCHFZWWHWVIWWPVCSWHABVC
    VDUHUGWWQSWUFFZWWHWWPVXRVCSWWPVDBVXMFZBVXOFZGZKZBHFZVXRWWOWXBBVDWWOVCUYIFZKWXBWEAVCUFWXDWXAWXDVC
    UYRFZVCUYTFZGWXAWBWDAVCUIWXEWWSWXFWWTABVCCUJZABVCDUJZUKULUNULUGWXCVDWXABHFZKVXRWXABVDUFWXIVXQWXI
    VDWWSBHFZVDWWTBHFZGVXQWWSWWTBVDUIWXJVXNWXKVXPBVDVXMUMZBVDVXOUMZUKULUNULULUGWWRSWUJFZKWWHVXQVCSUF
    WXNWWGWXNSWULFZSWUNFZGWWGVXNVXPVCSUIWXOWWEWXPWWFVCVDSCUJZVCVDSDUJZUKULUNULZULULWWNSVDVCVXIAHZFZB
    HFZVCHFZWWJWVJWYBVCSVXIABVCVDUHUGWYCSWUHFZWWJWYBVXTVCSWYBVDWWSWWTKZVBZBHFZVXTWYAWYFBVDWYAWXEVCWL
    AHZFZVBWYFWBWLAVCVKWXEWWSWYIWYEWXGWYIWXFKWYEWDAVCUFWXFWWTWXHUNULVLULUGWYGWXJVDWYEBHFZVBVXTWWSWYE
    BVDVKWXJVXNWYJVXSWXLWYJWXKKVXSWWTBVDUFWXKVXPWXMUNULVLULULUGWYDWXOSWURFZVBWWJVXNVXSVCSVKWXOWWEWYK
    WWIWXQWYKWXPKWWIVXPVCSUFWXPWWFWXRUNULVLULZULULUTULUGWWLRWWHVDHFZRWWJVDHFZPWWDWWHWWJVDRVJWYMVVPWY
    NWWCWYMRWWGVDHFZKVVPWWGVDRUFWYOUVJWYORWWEVDHFZRWWFVDHFZGUVJWWEWWFVDRUIWYPUVHWYQUVIVDRUUKUMZVDRUU
    MUMZUKULUNULWYNWYPRWWIVDHFZVBWWCWWEWWIVDRVKWYPUVHWYTWWBWYRWYTWYQKWWBWWFVDRUFWYQUVIWYSUNULVLULUTU
    LZULWWDRSVYOFZVDHFZWVQXUCWWDXUCWWLWWDXUBWWKVDRXUBWWRWYDPWWKVXRVXTVCSVJWWRWWHWYDWWJWXSWYLUTULUGXU
    AULURWVQXUCVYAVCVDSRUHURULULULUQUQVYCWVSSRVYBUSURULULULVXLVQVLVAVRWJWJVXKWNWJVQVXKRSVXJEFZRHUCZS
    HZUCZWNSRVXJUSXUGSUVHRSWMEFZVBZRHIZLZWNXUGUEUBXUJEFZUEHUCZUBHUCZXUKXUGUYEUYFKZVBZRHZUCZUBHUCXUNX
    UEXURSUBUBXUFFUBXUDSHFZRHUCXURXUDSUBRUPXUSXUPRXUSUBRSWXTFZBHFZSHFZXUPXUDXVASUBVXIABSRUHUGXVBUBWW
    CSHFZXUPXVAWWCSUBXVARVVQVVRKZVBZBHFZWWCXUTXVEBRXUTVWOSWYHFZVBXVEWBWLASVKVWOVVQXVGXVDVWQXVGVWPKXV
    DWDASUFVWPVVRVWRUNULZVLULUGXVFVXARXVDBHFZVBWWCVVQXVDBRVKVXAUVHXVIWWBVXCXVIVXBKWWBVVRBRUFVXBUVIVX
    DUNULZVLULULUGXVCUBUVHSHFZUBWWBSHFZVBXUPUVHWWBSUBVKXVKUYEXVLXUOSRUBCUJZXVLUBUVISHFZKXUOUVISUBUFX
    VNUYFSRUBDUJUNULZVLULULULUQULUOXURXUMUBXURYOYQKZVBZUEHUCXUMXUPXVQRUEUEXUQFZVUFUEXUORHFZVBXVQUYEX
    UORUEVKVUFYOXVSXVPVUHXVSVUGKXVPUYFRUEUFVUGYQVUIUNULVLULZUOXVQXULUEXVQUEUBXUISHFZRHFZXULXWBXVQXWB
    XVRXVQXWAXUPRUEXWAXVKUBXUHSHFZVBXUPUVHXUHSUBVKXVKUYEXWCXUOXVMXWCUBRXVGBHFZSHFZXUOXUHXWDSUBWLABSR
    UHUGXWEXVLXUOXWDWWBSUBXWDXVIWWBXVGXVDBRXVHUGXVJULUGXVOULULVLULUGXVTULURXULXWBXUISRUBUEUHURULUQUL
    UQULXUKXUNUBUEXUJUSURULWNXUKSRCWMVSURULULUTVAVTVI $.
$}

$( q11_521: PM *11.521, Vol. I (1910) p. 164; Lean PM.q11_521 at ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i m $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j m $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k m $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d m ph2 $.
  $d m ps2 $.
  $d m t $.
  $d m u $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 w $.
  $d ps2 x $.
  $d ps2 y $.
  $d ps2 z $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_521 $p |- ( -. ( ex2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) /\ -. ( ( ps2 x ) y ) ) ) ) ) <-> ( fimp2 ph2 ps2 ) ) $=
    ( tap2 wap wn wa tlam tlam2 wex2 wfimp2 wb v.u v.v q11_52 v.i v.t wex df-ex2 v.j wall df-ex
    v.k cv-bneg0 cv-red0 cv-bl2 bt-and0 cv-bap2a cv-neg cv-trans cv-bap0 cv-and cv-cbv0
    cv-ball00 cv-all0 cv-sym wi wall2 df-fimp2 df-all2 v.m bt-imp0 cv-imp cv-iff cv-mp t4_12
    qiffMp ax-mp qiffSymm v.z v.w t2_14 t2_05 t2_12 qiffI bt-iff0 q11_11 wfiff2 q11_33 df-fiff2
    qiffTrans )
    ABACEFZBADEZFZGZHZBIJZKZGZCAWFGZBIJZLZCDLZWMWJWIWMGZMZWMWJMZAWCBANONDEFZGZOIJZEFZHZBIJZKZCAXAGZB
    IJZLZGZMWPABCWTPXDWIXHWOXDQRXCEFZQIZSZRIZSZWIRQXCTXMUAXLFZGZUAIZUBZGZWIUAXLUCXRRUAWHEFZRIZSZUAIZ
    SZWIXRQYBFZGZQIZUBZGZYCXQYGXQRUDCEFZRUDDEFZGZHZGZRIUBZGZGZUDIUBZYGXOYPUAUDUDXPFUDXNUAIFZGYPXNUAU
    DUEYRYOYRUDUDUACEZFZUDUADEZFZGZHZGZUDIZUBZGZUAIFZYOXNUUHUAUDXNUAUAXJFZGZUAIZUBZGZRIFZUUHXKUUNRUA
    UAXJUCUFUUOUAUUMRIFZGUUHUUMRUAUEUUPUUGUUPUAUDRCEZFZUDRDEZFZGZHZGZUDIUBZRIFZUUGUUMUVDRUAUUKUVCUAU
    DUDUULFUDUUJUAIFZGUVCUUJUAUDUEUVFUVBUVFUDUAUUQFZUAUUSFZGZHZUAIFZUVBUUJUVJUAUDUUJUAQRXBAIFZBIFZQI
    FZUVJXIUVMQUAXBABRQUGUFUVNUAQUUQFZQUUSFZGZHZQIFZUVJUVMUVRQUAUVMQBUUQFZBUUSFZGZHZBIFZUVRUVLUWCBQU
    VLRWCAIZFZRXAAIFZHUWCWCXAARUHUWFUVTUWGUWBABRCUIZUWGRBAWSNIFZOIFZAIFZUWBXAUWJARWSNOABUGUFUWKRWFAI
    ZFZUWBUWJWFARUWJBOWDFZGZOIFZWFUWIUWOOBUWIAWRNIFZGUWOWRNAUEUWQUWNNOADUIUJUKUFUWPBUWNOIFZGWFUWNOBU
    EUWRWEOBWDULUJUKUKUFUWMRWEAIZFZGUWBWEARUEUWTUWAABRDUIZUJUKZUKUKZUMUKUFUWDQUVTBIFZQUWBBIFZHUVRUVT
    UWBBQUHUXDUVOUXEUVQBQUUQULZUXEQUWABIFZGUVQUWABQUEUXGUVPBQUUSULZUJUKZUMUKUKUFUVSUAUVOQIFZUAUVQQIF
    ZHUVJUVOUVQQUAUHUXJUVGUXKUVIQUAUUQULUXKUAUVPQIFZGUVIUVPQUAUEUXLUVHQUAUUSULUJUKUMUKUKUKUFUVKUDUVG
    UAIFZUDUVIUAIFZHUVBUVGUVIUAUDUHUXMUURUXNUVAUAUDUUQULUXNUDUVHUAIFZGUVAUVHUAUDUEUXOUUTUAUDUUSULUJU
    KUMUKUKUJUKUNUFUVEUAUVCRIFZUDIUBUUGUVCRUAUDUOUXPUUEUDUXPUAUVBRIFZGUUEUVBRUAUEUXQUUDUXQUAUURRIFZU
    AUVARIFZHUUDUURUVARUAUHUXRYTUXSUUCRUDUACUIUXSUAUUTRIFZGUUCUUTRUAUEUXTUUBRUDUADUIUJUKUMUKUJUKUPUK
    UKUJUKUKUFUUIUDUUGUAIZFZGYOUUGUAUDUEUYBYNUYBUDRYSFZRUUAFZGZHZGZRIUBZUAIFZYNUUGUYHUAUDUUEUYGUDRRU
    UFFRUUDUDIFZGUYGUUDUDRUEUYJUYFUYJRYTUDIFZRUUCUDIFZHUYFYTUUCUDRUHUYKUYCUYLUYEUDRYSULUYLRUUBUDIFZG
    UYEUUBUDRUEUYMUYDUDRUUAULUJUKUMUKUJUKUNUFUYIUDUYGUAIFZRIUBYNUYGUAUDRUOUYNYMRUYNUDUYFUAIFZGYMUYFU
    AUDUEUYOYLUYOUDUYCUAIFZUDUYEUAIFZHYLUYCUYEUAUDUHUYPYIUYQYKUARUDCUIUYQUDUYDUAIFZGYKUYDUAUDUEUYRYJ
    UARUDDUIUJUKUMUKUJUKUPUKUKUJUKUKUJUKUNYGYQYEYPQUDUDYFFUDYDQIFZGYPYDQUDUEUYSYOUYSUDUDQCEZFZUDQDEZ
    FZGZHZGZUDIZUBZGZQIFZYOYDVUIQUDYDQQXTFZGZQIZUBZGZUAIFZVUIYAVUOUAQQXTUCUFVUPQVUNUAIFZGVUIVUNUAQUE
    VUQVUHVUQQUYAFZVUHVUNUUGUAQVULUUEQUDUDVUMFUDVUKQIFZGUUEVUKQUDUEVUSUUDVUSUDQYSFZQUUAFZGZHZQIFZUUD
    VUKVVCQUDVUKQRUAWGAIFZBIFZRIFZVVCXSVVFRQWGABUARUGUFVVGQUYFRIFZVVCVVFUYFRQVVFRBYSFZBUUAFZGZHZBIFZ
    UYFVVEVVLBRVVEUAUWEFZUAUWLFZHVVLWCWFAUAUHVVNVVIVVOVVKABUACUIVVOUAUWSFZGVVKWEAUAUEVVPVVJABUADUIUJ
    UKZUMUKUFVVMRVVIBIFZRVVKBIZFZHUYFVVIVVKBRUHVVRUYCVVTUYEBRYSULVVTRVVJBIZFZGUYEVVJBRUEVWBUYDBRUUAU
    LUJUKUMUKUKUFVVHQUYCRIFZQUYERIFZHVVCUYCUYERQUHVWCVUTVWDVVBRQYSULVWDQUYDRIFZGVVBUYDRQUEVWEVVARQUU
    AULUJUKUMUKUKUKUFVVDUDVUTQIFZUDVVBQIFZHUUDVUTVVBQUDUHVWFYTVWGUUCQUDYSULZVWGUDVVAQIFZGUUCVVAQUDUE
    VWIUUBQUDUUAULZUJUKZUMUKUKUJUKUNUFVURQUUEUAIFZUDIUBVUHUUEUAQUDUOVWLVUFUDVWLQUUDUAIFZGVUFUUDUAQUE
    VWMVUEVWMQYTUAIZFZQUUCUAIZFZHVUEYTUUCUAQUHVWOVUAVWQVUDUAUDQCUIVWQQUUBUAIZFZGVUDUUBUAQUEVWSVUCUAU
    DQDUIUJUKUMUKUJUKUPUKUKUJUKUKUFVUJUDVUHQIFZGYOVUHQUDUEVWTYNVWTUDRUYTFZRVUBFZGZHZGZRIUBZQIFZYNVUH
    VXFQUDVUFVXEUDRRVUGFRVUEUDIFZGVXEVUEUDRUEVXHVXDVXHRVUAUDIFZRVUDUDIFZHVXDVUAVUDUDRUHVXIVXAVXJVXCU
    DRUYTULVXJRVUCUDIFZGVXCVUCUDRUEVXKVXBUDRVUBULUJUKUMUKUJUKUNUFVXGUDVXEQIFZRIUBYNVXEQUDRUOVXLYMRVX
    LUDVXDQIFZGYMVXDQUDUEVXMYLVXMUDVXAQIFZUDVXCQIFZHYLVXAVXCQUDUHVXNYIVXOYKQRUDCUIVXOUDVXBQIFZGYKVXB
    QUDUEVXPYJQRUDDUIUJUKUMUKUJUKUPUKUKUJUKUKUJUKUNUQUKUJYCYHQYBUCUQUKWIYCUARWHTUQUKUKUKXGWMXGRUVOQR
    XFEFZURZQIJZUSZWMRQCXFUTVXTUDUAVXSEFZUDIUBZUAIZUBZWMUAUDVXSVAVYDUAYTUDUAWLEFZURZUDIJZUSZWMVYDQRV
    YGEFZQIUBZRIZUBZVYHVYDQVBCEZFZQVBDEZFZGZGZURZQIZUBZVBIUBZVYLVYDUDVYMFZUDVYOFZGZGZURZUDIUBZVBIUBW
    UBVYBWUHUAVBVBVYCFVBVYAUAIFZUDIUBWUHVYAUAVBUDUOWUIWUGUDWUIVBUDUAVXRRIFZQIFZUAIFZWUGVYAWUKUAVBVXR
    RQUAUDUGUFWULVBYTUUCGZURZUAIFZWUGWUKWUNUAVBWUKUDVUTVVBGZURZQIZFZWUNWUJWUQQUDWUJUAUVORIZFZUAVXQRI
    FZURWUQUVOVXQRUAVCWVAVUTWVBWUPRQUACUIZWVBUAQRXEAIFZBIFZRIFZWUPVXQWVERUAXEABRQUGUFWVFUAUVQGZRIZFZ
    WUPWVEWVGRUAWVEQUWBGZBIFZWVGWVDWVJBQWVDUWGGWVJXAARUEUWGUWBUXCUJUKUFWVKUXEGWVGUWBBQUEUXEUVQUXIUJU
    KZUKUFWVIUAUVQRIZFZGWUPUVQRUAUEWVNVVBWVNUAUVPRIZFZGVVBUVPRUAUEWVPVVARQUADUIZUJUKUJUKZUKUKVDUKUFW
    USVWFUDWUPQIFZURWUNVUTWUPQUDVCVWFYTWVSWUMVWHWVSVWGGWUMVVBQUDUEVWGUUCVWKUJUKVDUKZUKUFWUOVBVWNFZVB
    WUMUAIZFZURWUGYTWUMUAVBVCWWAWUCWWCWUFUAUDVBCUIWWCVBVWPFZGWUFUUCUAVBUEWWDWUEWWDVBVWRFZGWUEUUBUAVB
    UEWWEWUDUAUDVBDUIUJUKUJUKVDUKUKUKUPUKUNWUHWUAVBWUAWUHVYSWUGQUDUDVYTFUDVYNQIFZUDVYRQIFZURWUGVYNVY
    RQUDVCWWFWUCWWGWUFQUDVYMULWWGUDVYQQIFZGWUFVYQQUDUEWWHWUEWWHUDVYPQIFZGWUEVYPQUDUEWWIWUDQUDVYOULUJ
    UKUJUKVDUKUNUQUPUKVYLWUBVYJWUARVBVBVYKFVBVYIRIFZQIUBWUAVYIRVBQUOWWJVYSQWWJVBQRVYFUAIFZUDIFZRIFZV
    YSVYIWWLRVBVYFUAUDRQUGUFWWMVBUVOWVGURZRIZFZVYSWWLWWNRVBWWLQUURUVAGZURZUDIFZWWNWWKWWRUDQWWKRVWNFZ
    RVYEUAIFZURWWRYTVYEUARVCWWTUURWXAWWQUAUDRCUIWXARUDUAWKAIZFZBIFZUAIFZWWQVYEWXDUARWKABUAUDUGUFWXER
    WWBFZWWQWXDWUMUARWXDUDVVKGZBIFZWUMWXCWXGBUDWXCVVOGWXGWFAUAUEVVOVVKVVQUJUKUFWXHUDVVSFZGWUMVVKBUDU
    EWXIUUCWXIUDVWAFZGUUCVVJBUDUEWXJUUBBUDUUAULUJUKUJUKUKUFWXFRVWPFZGWWQUUCUARUEWXKUVAWXKRVWRFZGUVAU
    UBUARUEWXLUUTUAUDRDUIUJUKUJUKUKUKVDUKUFWWSQUURUDIFZQWWQUDIFZURWWNUURWWQUDQVCWXMUVOWXNWVGUDQUUQUL
    WXNQUVAUDIFZGWVGUVAUDQUEWXOUVQWXOQUUTUDIFZGUVQUUTUDQUEWXPUVPUDQUUSULUJUKUJUKVDUKUKUFWWPVBWUTFZVB
    WVHFZURVYSUVOWVGRVBVCWXQVYNWXRVYRRQVBCUIWXRVBWVMFZGVYRUVQRVBUEWXSVYQWXSVBWVOFZGVYQUVPRVBUEWXTVYP
    RQVBDUIUJUKUJUKVDUKUKUKUPUKUNUQUKVYHVYLRQVYGVAUQUKWMVYHUAUDCWLUTUQUKUKUKUJVEVFWPWQWIWMVGVHVIVJVK
    VLVKCEZFZVLVKDEZFZGZGZURZWYBWYDURZMZVLIJZUSZWMWNMZONWYJNOCEZFZNODEZFZGZGZURZWYNWYPURZMZNOWYJEFZW
    YSWYTWYRWYPURWYSWYTURWYPVMWYNWYRWYPVNVIWYPWYRURWYTWYSURWYPVOWYNWYPWYRVNVIVPXUANOWYIVKIZFZVLIFZXU
    BXUEXUAXUENVLWYMFZVLWYOFZGZGZURZXUFXUGURZMZVLIFZXUAXUDXULVLNXUDOWYGVKIZFZOWYHVKIZFZMXULWYGWYHVKO
    VQXUOXUJXUQXUKXUOOWYBVKIZFZOWYFVKIZFZURXUJWYBWYFVKOVCXUSXUFXVAXUIVKVLOCUIZXVAOWYEVKIZFZGXUIWYEVK
    OUEXVDXUHXVDOWYDVKIZFZGXUHWYDVKOUEXVFXUGVKVLODUIZUJUKUJUKVDUKXUQXUSXVFURXUKWYBWYDVKOVCXUSXUFXVFX
    UGXVBXVGVDUKVEUKUFXUMNXUJVLIFZNXUKVLIFZMXUAXUJXUKVLNVQXVHWYSXVIWYTXVHNXUFVLIFZNXUIVLIFZURWYSXUFX
    UIVLNVCXVJWYNXVKWYRVLNWYMULZXVKNXUHVLIFZGWYRXUHVLNUEXVMWYQXVMNXUGVLIFZGWYQXUGVLNUEXVNWYPVLNWYOUL
    ZUJUKUJUKVDUKXVIXVJXVNURWYTXUFXUGVLNVCXVJWYNXVNWYPXVLXVOVDUKVEUKUKUQXUBXUEWYIVKVLONUGUQUKVFVRAWC
    WKURZBIJZAWCWEURZBIJZVSZXVQUSZXVSUSZMZURWYKWYLURXVQXVSVTXVTWYKXWCWYLXVTVKVLVKXVQEFZVLVKXVSEFZMZV
    LIJZUSZWYKVKVLXVQXVSWAXWHQRXWGEFZQIUBZRIUBZWYKRQXWGVAXWKQRWYJEFZQIUBZRIUBZWYKXWJXWMRXWIXWLQXWIQR
    XWFVKIFZVLIFZXWLXWFVKVLRQUGXWPWWNUVOUVPURZMZXWLXWPQVLUUQFZVLUUSFZGZGZURZXWSXWTURZMZVLIFZXWRXWOXX
    EVLQXWORXWDVKIFZRXWEVKIFZMXXEXWDXWEVKRVQXXGXXCXXHXXDXXGRVLVKXVPAIZFZBIFZVKIFZXXCXWDXXKVKRXVPABVK
    VLUGUFXXLRXUNFZXXCXXKWYGVKRXXKVLBWYAFZBWYCFZGZGZURZBIFZWYGXXJXXRBVLXXJVKUWEFZVKWXBFZURXXRWCWKAVK
    VCXXTXXNXYAXXQABVKCUIZXYAVKUWLFZGXXQWFAVKUEXYCXXPXYCVKUWSFZGXXPWEAVKUEXYDXXOABVKDUIZUJUKUJUKVDUK
    UFXXSVLXXNBIFZVLXXQBIFZURWYGXXNXXQBVLVCXYFWYBXYGWYFBVLWYAULZXYGVLXXPBIFZGWYFXXPBVLUEXYIWYEXYIVLX
    XOBIFZGWYEXXOBVLUEXYJWYDBVLWYCULZUJUKUJUKVDUKUKUFXXMRXURFZRXUTFZURXXCWYBWYFVKRVCXYLXWSXYMXXBVKVL
    RCUIZXYMRXVCFZGXXBWYEVKRUEXYOXXAXYORXVEFZGXXAWYDVKRUEXYPXWTVKVLRDUIZUJUKUJUKVDUKZUKUKXXHRVLVKXVR
    AIZFZBIFZVKIFZXXDXWEYUAVKRXVRABVKVLUGUFYUBRXUPFZXXDYUAWYHVKRYUAVLXXNXXOURZBIFZWYHXYTYUDBVLXYTXXT
    XYDURYUDWCWEAVKVCXXTXXNXYDXXOXYBXYEVDUKUFYUEXYFXYJURWYHXXNXXOBVLVCXYFWYBXYJWYDXYHXYKVDUKUKUFYUCX
    YLXYPURXXDWYBWYDVKRVCXYLXWSXYPXWTXYNXYQVDUKZUKUKVEUKUFXXFQXXCVLIFZQXXDVLIFZMXWRXXCXXDVLQVQYUGWWN
    YUHXWQYUGQXWSVLIFZQXXBVLIFZURWWNXWSXXBVLQVCYUIUVOYUJWVGVLQUUQULZYUJQXXAVLIFZGWVGXXAVLQUEYULUVQYU
    LQXWTVLIFZGUVQXWTVLQUEYUMUVPVLQUUSULZUJUKUJUKVDUKYUHYUIYUMURXWQXWSXWTVLQVCYUIUVOYUMUVPYUKYUNVDUK
    VEUKZUKXWRQRXUCFZVLIFZXWLYUQXWRYUQXXFXWRYUPXXEVLQYUPXXMYUCMXXEWYGWYHVKRVQXXMXXCYUCXXDXYRYUFVEUKU
    FYUOUKUQXWLYUQWYIVKVLRQUGUQUKUKUKUPUPWYKXWNRQWYJVAUQUKUKUKXWAWMXWBWNXWAQRXVQEFZQIUBZRIZUBZWMRQXV
    QVAYVARUVOQRWLEFZURZQIJZUSZWMYVAUDUAYVDEFZUDIUBZUAIUBZYVEYVAWURUBZUAIUBYVHYUSYVIRUAUAYUTFUAYURRI
    FZQIUBYVIYURRUAQUOYVJWUQQYVJUAQRXXIFZBIFZRIFZWUQYURYVLRUAXVPABRQUGUFYVMUAWWOFZWUQYVLWWNRUAYVLQUV
    TWVJURZBIFZWWNYVKYVOBQYVKUWFRWXBFZURYVOWCWKARVCUWFUVTYVQWVJUWHYVQUWMGWVJWFARUEUWMUWBUXBUJUKZVDUK
    UFYVPUXDWVKURWWNUVTWVJBQVCUXDUVOWVKWVGUXFWVLVDUKUKUFYVNWVAWVIURWUQUVOWVGRUAVCWVAVUTWVIWUPWVCWVRV
    DUKUKUKUPUKUNYVIYVGUAYVIWUNUDIUBYVGWUQWUNQUDWVTUNWUNYVFUDWUNUDUAYVCRIFZQIFZYVFYVTWUNYVTWUSWUNYVS
    WUQQUDYVSWVAUAYVBRIFZURWUQUVOYVBRUAVCWVAVUTYWAWUPWVCYWAUAQYVQBIFZRIFZWUPYVBYWBRUAWKABRQUGUFYWCWV
    IWUPYWBWVGRUAYWBWVKWVGYVQWVJBQYVRUFWVLUKUFWVRUKUKVDUKUFWVTUKUQYVFYVTYVCRQUAUDUGUQUKUPUKUPUKYVEYV
    HUAUDYVDVAUQUKWMYVERQCWLUTUQUKUKXWBQRXVSEFZQIUBZRIZUBZWNRQXVSVAYWGRXWQQIJZUSZWNYWGUDUAYWHEFZUDIU
    BZUAIUBZYWIYWGVUTVVAURZQIZUBZUAIUBYWLYWEYWORUAUAYWFFUAYWDRIFZQIUBYWOYWDRUAQUOYWPYWMQYWPUAQRXYSFZ
    BIFZRIFZYWMYWDYWRRUAXVRABRQUGUFYWSUAXWQRIFZYWMYWRXWQRUAYWRQUVTUWAURZBIFZXWQYWQYXABQYWQUWFUWTURYX
    AWCWEARVCUWFUVTUWTUWAUWHUXAVDUKUFYXBUXDUXGURXWQUVTUWABQVCUXDUVOUXGUVPUXFUXHVDUKUKUFYWTWVAWVPURYW
    MUVOUVPRUAVCWVAVUTWVPVVAWVCWVQVDUKZUKUKUPUKUNYWOYWKUAYWOYTUUBURZUDIUBYWKYWMYXDQUDUDYWNFZVWFVWIUR
    YXDVUTVVAQUDVCVWFYTVWIUUBVWHVWJVDUKZUNYXDYWJUDYXDUDYWTQIFZYWJYXGYXDYXGYXEYXDYWTYWMQUDYXCUFYXFUKU
    QYWJYXGXWQRQUAUDUGUQUKUPUKUPUKYWIYWLUAUDYWHVAUQUKWNYWIRQCDUTUQUKUKVEVDVFVIWB $.
$}

$( q11_53: PM *11.53, Vol. I (1910) p. 164; Lean PM.q11_53 at ind, ind. $)
${
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d ps y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_53 $p |- ( ( all2 ( \ x . ( \ y . ( ( ph x ) -> ( ps y ) ) ) ) ) <-> ( ( ex ph ) -> ( all ps ) ) ) $=
    ( wap wi tlam tlam2 wall2 wall wex wb v.v q10_21 bt-imp0 cv-bvac0 cv-bap0 cv-imp cv-trans
    cv-cbv0 cv-sym cv-ball00 cv-all0 cv-iff cv-mp q10_11_271 v.t v.u tap2 cv-red0 cv-bl2
    df-all2 cv-refl q10_23 qiffTrans )
    AACEZBDEZFZBGZHZIZUPDJZFAGZJZCKVBFUSJZAGZJZVDLVAVDLMVFVCMCEZADEZFZAGJZVHVBFZLMVFEZMVCEZLVHADNVKV
    MVLVNVKVHUQFZBGZJZVMVQVKVOVJBAAVPEAVHBGEZAUQBGZEZFVJVHUQBAOVRVHVTVIVHBAPBADQRSTUAVMVQVMMURAGZEZB
    GJVQURAMBUBWBVOBWBMUPAGZEZMUQAGZEZFVOUPUQAMOWDVHWFUQAMCQZUQAMPRSUCSUASVNVLVNWDMVBAGEZFVLUPVBAMOW
    DVHWHVBWGVBAMPRSUAUDUEUFVGVAVDVDVGUGUHUTUIEZUGGJZUHGJZVAVGUHCEZUQFZBGZJZUHGJWKVEWOAUHUHVFEUHWAEZ
    BGZJWOURAUHBUBWPWMBWPUHWCEZUHWEEZFWMUPUQAUHOWRWLWSUQAUHCQUQAUHPRSZUCSTWOWJUHWOWLUGDEZFZUGGJWJWMX
    BBUGUGWNEZUGWLBGEZUGVSEZFXBWLUQBUGOXDWLXEXAWLBUGPBUGDQRSZTXBWIUGXBUGWQEZWIXGXBXGXCXBWPWMBUGWTUJX
    FSUAWIXGURABUHUGUKUASUCSUCSVAWKUHUGUTULUASVDUMUDUEVBACUNUO $.
$}

$( qex_and_perm: a lemma of the Lean repository; Lean PM.qex_and_perm at ind. $)
${
  $d p v $.
  $d p x $.
  $d ph v $.
  $d ph x $.
  $d v x $.
  qex_and_perm $p |- ( ( ex ( \ x . ( ( ph x ) /\ p ) ) ) <-> ( ( ex ph ) /\ p ) ) $=
    ( wap wa tlam wex v.v wb t4_3 bt-and0 cv-bap0 cv-bvac0 cv-and cv-trans cv-sym cv-iff cv-mp
    q10_11_281 q10_35 qiffTrans )
    BCDZAEBFZGAUBEBFZGZCGZAEZHUCUDHCDZAEZAUHEZIHUCDZHUDDZIUHAJUIUKUJULUKUIUKHUBBFDZHABFDZEUIUBABHKUM
    UHUNABHCLZABHMZNOPULUJULUNUMEUJAUBBHKUNAUMUHUPUONOPQRSUEAUFEUGABCTAUFJUAUA $.
$}

$( q11_54: PM *11.54, Vol. I (1910) p. 164; Lean PM.q11_54 at ind, ind. $)
${
  $d i j $.
  $d i ph $.
  $d i ps $.
  $d i t $.
  $d i u $.
  $d i x $.
  $d i y $.
  $d j ph $.
  $d j ps $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d ps y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_54 $p |- ( ( ex2 ( \ x . ( \ y . ( ( ph x ) /\ ( ps y ) ) ) ) ) <-> ( ( ex ph ) /\ ( ex ps ) ) ) $=
    ( wap wa tlam tlam2 wex2 wex wb v.v q10_35 v.u wn wall df-ex bt-and0 cv-bvac0 cv-bap0
    cv-and cv-trans cv-neg cv-all0 cv-red0 cv-bneg0 cv-ball00 cv-sym cv-iff cv-mp q10_11_281
    v.t tap2 v.i cv-cbv0 v.j cv-bl2 df-ex2 cv-refl qex_and_perm qiffTrans )
    AACEZBDEZFZBGZHZIZVBDJZFAGZJZCJVHFVEJZAGZJZVJKVGVJKLVLVILCEZADEZFAGZJZVNVHFZKLVLEZLVIEZKVNADMVQV
    SVRVTVQVNNDEZFZOZNGPZOZVSVQNVPEZOZNGPZOWENVPQWHWDWGWCNWFWBWFNVNAGEZNVOAGEZFWBVNVOANRWIVNWJWAVNAN
    SANDTUAUBUCUDUCUBVSWEVSLNVEEZOZNGZPZOZAGZEZWEVKWOALNVEQZUEWQLWNAGZEZOWEWNALUFWTWDWTLWLAGEZNGPWDW
    LALNUGXAWCNXALWKAGEZOWCWKALUFXBWBXBLVBWAFZAGEZWBWKXCALWKNVBBGEZNVCBGZEZFXCVBVCBNRXEVBXGWAVBBNSBN
    DTUAUBZUEXDLVBAGZEZLWAAGEZFWBVBWAALRXJVNXKWAALCTZWAALSUAUBUBUCUBUDUBUCUBUBUHUBVTVRVTXJLVHAGEZFVR
    VBVHALRXJVNXMVHXLVHALSUAUBUHUIUJUKVMVGVJVJVMNVLEZOZNGZPZOZVGNVLQXRULNVFUMEZULGZJZNGZJZVGXRUNYBEZ
    OZUNGPZOZYCXQYFXQUNCEZULDEZFZOZULGPZOZOZUNGPYFXOYNNUNUNXPEUNXNNGEZOYNXNNUNUFYOYMYOUNNCEZYIFZOZUL
    GPZOZNGEZYMXNYTNUNXNNWPEZYTVKWOANWRUEUUBNWSEZOYTWNANUFUUCYSUUCNVBYIFZOZULGPZAGEZYSWNUUFANWLUUENU
    LULWMEULWKNGEZOUUEWKNULUFUUHUUDUUHULXCNGEZUUDWKXCNULXHUEUUIULVBNGEZULWANGEZFUUDVBWANULRUUJVBUUKY
    IVBNULSNULDTUAUBUBUCUBUOUEUUGNUUEAGEZULGPYSUUEANULUGUULYRULUULNUUDAGEZOYRUUDANUFUUMYQUUMNXIEZNYI
    AGEZFYQVBYIANRUUNYPUUOYIANCTZYIANSUAUBUCUBUDUBUBUCUBUBUEUUAUNYSNGEZOYMYSNUNUFUUQYLUUQUNYRNGEZULG
    PYLYRNUNULUGUURYKULUURUNYQNGEZOYKYQNUNUFUUSYJUUSUNYPNGEZUNYINGEZFYJYPYINUNRUUTYHUVAYINUNCTZYINUN
    SUAUBUCUBUDUBUCUBUBUCUBUOYNYEUNYMYDYMYHUPDEZFZOZUPGZPZOZYDYLUVGUVGYLUVEYKUPULULUVFEULUVDUPGEZOYK
    UVDUPULUFUVIYJUVIULYHUPGEZULUVCUPGEZFYJYHUVCUPULRUVJYHUVKYIYHUPULSUPULDTUAUBUCUBUOUHUCYDUVHYDUNU
    NXTEZOZUNGZPZOZNGEZUVHYAUVPNUNUNXTQUEUVQUNUVONGEZOUVHUVONUNUFUVRUVGUVRUNYPUVCFZOZUPGPZNGEZUVGUVO
    UWANUNUVMUVTUNUPUPUVNEUPUVLUNGEZOUVTUVLUNUPUFUWCUVSUWCUPYPUNDEZFZUNGEZUVSUVLUWEUNUPUVLUNULNVDAGE
    ZBGEZULGEZUWEXSUWHULUNVDABNULUQUEUWIUNYQULGEZUWEUWHYQULUNUWHULYPVCFZBGEZYQUWGUWKBULUWGUUNNVCAGEZ
    FUWKVBVCANRUUNYPUWMVCUUPVCANSUAUBUEUWLULYPBGEZULXFEZFYQYPVCBULRUWNYPUWOYIYPBULSBULDTUAUBUBUEUWJU
    NYPULGEZUNYIULGEZFUWEYPYIULUNRUWPYPUWQUWDYPULUNSULUNDTUAUBUBUBUEUWFUPYPUNGEZUPUWDUNGEZFUVSYPUWDU
    NUPRUWRYPUWSUVCYPUNUPSUNUPDTUAUBUBUCUBUOUEUWBUNUVTNGEZUPGPUVGUVTNUNUPUGUWTUVEUPUWTUNUVSNGEZOUVEU
    VSNUNUFUXAUVDUXAUUTUNUVCNGEZFUVDYPUVCNUNRUUTYHUXBUVCUVBUVCNUNSUAUBUCUBUDUBUBUCUBUBUHUBUCUDUBUCYC
    YGUNYBQUHUBVGYCNULVFURUHUBUBVJUSUIUJVHACUTVA $.
$}

$( q11_55: PM *11.55, Vol. I (1910) p. 165; Lean PM.q11_55 at ind, ind. $)
${
  $d i j $.
  $d i ph $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i x $.
  $d i y $.
  $d j ph $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j x $.
  $d j y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_55 $p |- ( ( ex2 ( \ x . ( \ y . ( ( ph x ) /\ ( ( ps2 x ) y ) ) ) ) ) <-> ( ex ( \ x . ( ( ph x ) /\ ( ex ( ps2 x ) ) ) ) ) ) $=
    ( wap tap2 wa tlam wex wb wall tlam2 wex2 v.v q10_35 v.u wn df-ex bt-and0 cv-bvac0 cv-bap0
    cv-and cv-trans cv-neg cv-all0 cv-refl cv-iff bt-iff0 cv-red0 cv-bneg0 cv-ball00 cv-bap2a
    cv-sym cv-mp q10_11 wfiff wi q10_281 df-fiff v.t cv-cbv0 v.i v.j cv-bl2 df-ex2 cv-imp ax-mp
    )
    BCEZABDFZEZGAHZIZVHVIIZGZJZBHZKZAACEZBADFZEZGZBHZLZMZVRVSIZGAHZIZJZNVPNCEZANDFZEZGAHZIZWIWJIZGZJ
    ZNVPEZWIAWJOWPWIPWJEZGZQZPHKZQZWIWRQZPHKZQZGZJZWQWMXBWOXFWMPWLEZQZPHKZQXBPWLRXJXAXIWTPXHWSXHPWIA
    HEZPWKAHEZGWSWIWKAPSXKWIXLWRWIAPTAPWJUAUBUCUDUEUDUCWIWIWNXEWIUFPWJRUBUGWQXGWQNVLBHZEZNVNBHZEZJXG
    VLVNBNUHXNXBXPXFXNNPVKEZQZPHZKZQZBHZEZXBVLYABNPVKRZUIYCNXTBHZEZQXBXTBNUJYFXAYFNXRBHEZPHKXAXRBNPU
    KYGWTPYGNXQBHEZQWTXQBNUJYHWSYHNVHPVIEZGZBHEZWSXQYJBNXQPVHAHEZPVJAHEZGYJVHVJAPSYLVHYMYIVHAPTAPVIU
    AUBUCZUIYKNVHBHZEZNYIBHEZGWSVHYIBNSYPWIYQWRBNCUAZBPNDULZUBUCUCUDUCUEUCUDUCUCXPYPNVMBHZEZGXFVHVMB
    NSYPWIUUAXEYRUUANYIQZPHZKZQZBHZEZXEVMUUEBNPVIRZUIUUGNUUDBHZEZQXEUUDBNUJUUJXDUUJNUUBBHEZPHKXDUUBB
    NPUKUUKXCPUUKYQQXCYIBNUJYQWRYSUDUCUEUCUDUCUCUBUCUGUCUMUCUNUOWBIZAHZWFUPZUUMIZWGJZUQVQWHUQUUMWFUR
    UUNVQUUPWHUUNPUUMEZPWFEZJZPHKZVQPUUMWFUSUUTPCEZUTPDFZEZGZQZUTHKZQZUVAUVCQZUTHKZQZGZJZPHKZVQUUSUV
    LPUUQUVGUURUVKUUQPPWBEZQZPHZKZQZAHEZUVGUULUVRAPPWBRUIUVSPUVQAHEZQUVGUVQAPUJUVTUVFUVTPVRUTVSEZGZQ
    ZUTHKZAHEZUVFUVQUWDAPUVOUWCPUTUTUVPEUTUVNPHEZQUWCUVNPUTUJUWFUWBUWFUTVRPVSEZGZPHEZUWBUVNUWHPUTUVN
    PVRBHEZPVTBHEZGUWHVRVTBPSUWJVRUWKUWGVRBPTBPVSUAUBUCUIUWIUTVRPHEZUTUWGPHEZGUWBVRUWGPUTSUWLVRUWMUW
    AVRPUTTPUTVSUAZUBUCUCUDUCVAUIUWEPUWCAHEZUTHKUVFUWCAPUTUKUWOUVEUTUWOPUWBAHEZQUVEUWBAPUJUWPUVDUWPP
    VRAHEZPUWAAHEZGUVDVRUWAAPSUWQUVAUWRUVCAPCUAZAUTPDULZUBUCUDUCUEUCUCUDUCUCZUURUWQPWEAHEZGUVKVRWEAP
    SUWQUVAUXBUVJUWSUXBPUWGQZPHZKZQZAHEZUVJWEUXFAPPVSRUIUXGPUXEAHEZQUVJUXEAPUJUXHUVIUXHPUWAQZUTHKZAH
    EZUVIUXEUXJAPUXCUXIPUTUTUXDEUWMQUXIUWGPUTUJUWMUWAUWNUDUCVAUIUXKPUXIAHEZUTHKUVIUXIAPUTUKUXLUVHUTU
    XLUWRQUVHUWAAPUJUWRUVCUWTUDUCUEUCUCUDUCUCUBUCUGUEVQUVMVOUVLBPPVPEPXMEZPXOEZJUVLVLVNBPUHUXMUVGUXN
    UVKUXMPYBEZUVGVLYABPYDUIUXOPYEEZQUVGXTBPUJUXPUVFUXPPVHUTVIEZGZQZUTHKZBHEZUVFXTUXTBPXRUXSPUTUTXSE
    UTXQPHEZQUXSXQPUTUJUYBUXRUYBUTYJPHEZUXRXQYJPUTYNUIUYCUTVHPHEZUTYIPHEZGUXRVHYIPUTSUYDVHUYEUXQVHPU
    TTPUTVIUAZUBUCUCUDUCVAUIUYAPUXSBHEZUTHKUVFUXSBPUTUKUYGUVEUTUYGPUXRBHEZQUVEUXRBPUJUYHUVDUYHPYOEZP
    UXQBHEZGUVDVHUXQBPSUYIUVAUYJUVCBPCUAZBUTPDULZUBUCUDUCUEUCUCUDUCUCUXNUYIPYTEZGUVKVHVMBPSUYIUVAUYM
    UVJUYKUYMPUUFEZUVJVMUUEBPUUHUIUYNPUUIEZQUVJUUDBPUJUYOUVIUYOPUXQQZUTHKZBHEZUVIUUDUYQBPUUBUYPPUTUT
    UUCEUYEQUYPYIPUTUJUYEUXQUYFUDUCVAUIUYRPUYPBHEZUTHKUVIUYPBPUTUKUYSUVHUTUYSUYJQUVHUXQBPUJUYJUVCUYL
    UDUCUEUCUCUDUCUCUBUCUGUCVAUMUCUCUUOWDWGWGUUOUUQQZPHZKZQZWDPUUMRVUCUTPWCFEZUTHZIZPHZIZWDVUCVBVUGE
    ZQZVBHKZQZVUHVUBVUKVUBVBCEZUTVBDFZEZGZQZUTHKZQZQZVBHKVUKUYTVUTPVBVBVUAEVBUUQPHEZQVUTUUQPVBUJVVAV
    USVVAVBUVGPHEZVUSUUQUVGPVBUXAUIVVBVBUVFPHEZQVUSUVFPVBUJVVCVURVVCVBUVEPHEZUTHKVURUVEPVBUTUKVVDVUQ
    UTVVDVBUVDPHEZQVUQUVDPVBUJVVEVUPVVEVBUVAPHEZVBUVCPHEZGVUPUVAUVCPVBSVVFVUMVVGVUOPVBCUAZPUTVBDULUB
    UCUDUCUEUCUDUCUCUDUCVAVUTVUJVBVUSVUIVUSVUMVCVUNEZGZQZVCHZKZQZVUIVURVVMVVMVURVVKVUQVCUTUTVVLEUTVV
    JVCHEZQVUQVVJVCUTUJVVOVUPVVOUTVUMVCHEZUTVVIVCHEZGVUPVUMVVIVCUTSVVPVUMVVQVUOVUMVCUTTVCUTVUNUAUBUC
    UDUCVAUMUDVUIVVNVUIVBVBVUEEZQZVBHZKZQZPHEZVVNVUFVWBPVBVBVUERUIVWCVBVWAPHEZQVVNVWAPVBUJVWDVVMVWDV
    BUVAVCUVBEZGZQZVCHKZPHEZVVMVWAVWHPVBVVSVWGVBVCVCVVTEVCVVRVBHEZQVWGVVRVBVCUJVWJVWFVWJVCUVAVBUVBEZ
    GZVBHEZVWFVVRVWLVBVCVVRVBUTPWAAHEZBHEZUTHEZVWLVUDVWOUTVBWAABPUTVDUIVWPVBUVDUTHEZVWLVWOUVDUTVBVWO
    UTUVABUVBEZGZBHEZUVDVWNVWSBUTVWNUWQPVTAHEZGVWSVRVTAPSUWQUVAVXAVWRUWSABPDULUBUCUIVWTUTUVABHEZUTVW
    RBHEZGUVDUVAVWRBUTSVXBUVAVXCUVCUVABUTTBUTUVBUAUBUCUCUIVWQVBUVAUTHEZVBUVCUTHEZGVWLUVAUVCUTVBSVXDU
    VAVXEVWKUVAUTVBTUTVBUVBUAUBUCUCUCUIVWMVCUVAVBHEZVCVWKVBHEZGVWFUVAVWKVBVCSVXFUVAVXGVWEUVAVBVCTVBV
    CUVBUAUBUCUCUDUCVAUIVWIVBVWGPHEZVCHKVVMVWGPVBVCUKVXHVVKVCVXHVBVWFPHEZQVVKVWFPVBUJVXIVVJVXIVVFVBV
    WEPHEZGVVJUVAVWEPVBSVVFVUMVXJVVIVVHPVCVBDULUBUCUDUCUEUCUCUDUCUCUMUCUDUEUCUDVUHVULVBVUGRUMUCWDVUH
    PUTWCVEUMUCUCWGUFUGVFUNVG $.
$}

$( q11_56: PM *11.56, Vol. I (1910) p. 165; Lean PM.q11_56 at ind, ind. $)
${
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps x $.
  $d ps y $.
  $d t u $.
  $d t x $.
  $d t y $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_56 $p |- ( ( ( all ph ) /\ ( all ps ) ) <-> ( all2 ( \ x . ( \ y . ( ( ph x ) /\ ( ps y ) ) ) ) ) ) $=
    ( wall wa wap tlam tlam2 wall2 q10_33 qiffSymm wb v.v qall_and_perm bt-and0 cv-bvac0
    cv-bap0 cv-and cv-trans cv-cbv0 cv-sym cv-refl cv-iff cv-mp bt-iff0 cv-ball00 cv-all0
    q10_11 wfiff wi q10_271 v.u df-fiff cv-imp ax-mp v.t tap2 cv-red0 cv-bl2 df-all2 qiffTrans
    )
    CEDEZFZACGZVCFAHZEZAVEBDGZFZBHZIZJZVGVDVCACKLVGVJEZAHZEZMZVGVLMBCGZVCFZVQADGZFZAHEZMZBHZEZVPNWCN
    CGZVCFZWEVHFZBHZEZMZNWCGZWIWFWEVSFZAHZEZWFMWIWFMWEADOWNWIWFWFWIWNWGWLBAAWHGAWEBHGZAVHBHZGZFWLWEV
    HBAPWOWEWQVSWEBAQBADRSTUAUBWFUCZUDUELWJWFWNMZWKWFWFWIWNWRWNWIWLWGABBWMGBWEAHGZBVSAHGZFWGWEVSABPW
    TWEXAVHWEABQABDRZSTUAUBUDWKWSWKNVRBHZGZNWABHZGZMWSVRWABNUFXDWFXFWNXDNVQBHZGZNVCBHZGZFWFVQVCBNPXH
    WEXJVCBNCRZVCBNQSTXFNVTBHZGZAHEWNVTBNAUGXMWLAXMXHNVSBHZGZFWLVQVSBNPXHWEXOVSXKVSBNQSTUHTUDTUBTUEU
    IVFVNUJZVPUKWDVPUKVFVNULXPWDVPVPXPUMVFGZUMVNGZMZUMHEZWDUMVFVNUNXTUMCGZVCFZYAVSFZAHZEZMZUMHEZWDXS
    YFUMXQYBXRYEXQUMVEAHGZUMVCAHGZFYBVEVCAUMPYHYAYIVCAUMCRZVCAUMQSTXRYAVHFZBHZEZYEXRUMVIAHGZBHZEYMVI
    AUMBUGYNYKBYNYHUMVHAHGZFYKVEVHAUMPYHYAYPVHYJVHAUMQSTZUHTZYEYMYCYKABBYDGBYAAHGZXAFYKYAVSABPYSYAXA
    VHYAABQXBSTUAUBTUDUHWDYGWBYFBUMUMWCGUMXCGZUMXEGZMYFVRWABUMUFYTYBUUAYEYTUMXGGZUMXIGZFYBVQVCBUMPUU
    BYAUUCVCBUMCRZVCBUMQSTUUAUMXLGZAHEYEVTBUMAUGUUEYCAUUEUUBUMXNGZFYCVQVSBUMPUUBYAUUFVSUUDVSBUMQSTUH
    TUDTUAUBTTVPUCUOUEUPVGVGVOVLVGUCVOUQUMVKURGZUQHEZUMHEZVLVOYMUMHEUUIVMYMAUMYRUAYMUUHUMYMYAUQDGZFZ
    UQHEUUHYKUUKBUQUQYLGZUQYABHGZUQWPGZFUUKYAVHBUQPUUMYAUUNUUJYABUQQBUQDRSTZUAUUKUUGUQUUKUQYOGZUUGUU
    PUUKUUPUULUUKYNYKBUQYQUSUUOTUBUUGUUPVIABUMUQUTUBTUHTUHTVLUUIUMUQVKVAUBTUDUEVB $.
$}

$( q11_57: PM *11.57, Vol. I (1910) p. 165; Lean PM.q11_57 at ind. $)
${
  $d ph x $.
  $d ph y $.
  $d x y $.
  q11_57 $p |- ( ( all ph ) <-> ( all2 ( \ x . ( \ y . ( ( ph x ) /\ ( ph y ) ) ) ) ) ) $=
    ( wall wa wap tlam tlam2 wall2 t4_24 q11_56 qiffTrans )
    CDZMMEAACFBCFEBGHIMJABCCKL $.
$}

$( q11_58: PM *11.58, Vol. I (1910) p. 165; Lean PM.q11_58 at ind. $)
${
  $d ph x $.
  $d ph y $.
  $d x y $.
  q11_58 $p |- ( ( ex ph ) <-> ( ex2 ( \ x . ( \ y . ( ( ph x ) /\ ( ph y ) ) ) ) ) ) $=
    ( wex wa wap tlam tlam2 wex2 t4_24 q11_54 qiffSymm qiffTrans )
    CDZNNEZAACFBCFEBGHIZNJPOABCCKLM $.
$}

$( qimpCongr: a lemma of the Lean repository; Lean PM.qimpCongr at formulas only. $)
${
  qimpCongr.1 $e |- ( f -> e ) $.
  qimpCongr.2 $e |- ( ep -> fp ) $.
  qimpCongr $p |- ( ( e -> ep ) -> ( f -> fp ) ) $=
    ( wi t2_05 ax-mp t2_06 qsyl )
    ACGZADGZBDGZCDGLMGFACDHIBAGMNGEBADJIK $.
$}

$( q11_59: PM *11.59, Vol. I (1910) p. 165; Lean PM.q11_59 at ind. $)
${
  $d i j $.
  $d i k $.
  $d i m $.
  $d i n $.
  $d i ph $.
  $d i ps $.
  $d i v $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j ph $.
  $d j ps $.
  $d j v $.
  $d j w $.
  $d j x $.
  $d j y $.
  $d k m $.
  $d k n $.
  $d k ph $.
  $d k ps $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m w $.
  $d m x $.
  $d m y $.
  $d n ph $.
  $d n ps $.
  $d n w $.
  $d n x $.
  $d n y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph w $.
  $d ph x $.
  $d ph y $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps w $.
  $d ps x $.
  $d ps y $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d w y $.
  $d x y $.
  q11_59 $p |- ( ( fimp ph ps ) <-> ( fimp2 ( \ x . ( \ y . ( ( ph x ) /\ ( ph y ) ) ) ) ( \ x . ( \ y . ( ( ps x ) /\ ( ps y ) ) ) ) ) ) $=
    ( wfimp wap wa tlam tlam2 wfimp2 wi wall2 v.v wall wb q11_57 df-fimp cv-sym v.j v.i tap2
    df-all2 cv-bl2 bt-and0 bt-imp0 cv-bap0 cv-imp cv-trans cv-red0 cv-bvac0 cv-and cv-all0
    cv-iff cv-mp qiffMp v.u t3_47 q11_11 q11_32 df-fimp2 v.m v.k cv-refl cv-ball00 cv-cbv0
    ax-mp qsyl v.t v.w q11_1 t4_24 qiffMpr qimpCongr v.n q10_11_21 qiffI )
    CDEZAACFZBCFZGZBHIZAADFZBDFZGZBHIZJZVQAVRWBKZVSWCKZGZBHIZLZWFVQWKMCFZMDFZKZMHZNZAAWOFZBWOFZGZBHI
    ZLZOVQWKOABWOPWPVQXAWKVQWPMCDQRXASTWTUAFZSHNZTHNZWKTSWTUBXDSTWJUAFZSHNZTHNZWKXCXFTXBXESXBSTWSAHF
    ZBHFZXEWSABTSUCXITCFZTDFZKZSCFZSDFZKZGZXEXISXLWRGZBHFZXPXHXQBSXHTWQAHFZTWRAHFZGXQWQWRATUDXSXLXTW
    RXSTWGAHZFZXLWQWGATWQAWLMHZFZAWMMHZFZKWGWLWMMAUEYDVRYFWBMACUFMADUFUGUHUIYBTVRAHZFZTWBAHZFZKXLVRW
    BATUEYHXJYJXKATCUFZATDUFZUGUHZUHWRATUJUKUHUIXRSXLBHFZSWRBHFZGXPXLWRBSUDYNXLYOXOXLBSUJZYOSWHBHZFZ
    XOWRWHBSWRBYCFZBYEFZKWHWLWMMBUEYSVSYTWCMBCUFMBDUFUGUHUIYRSVSBHZFZSWCBHZFZKXOVSWCBSUEUUBXMUUDXNBS
    CUFZBSDUFZUGUHZUHUKUHUHXPSTWIAHZFZBHFZXEUUJXPUUJSXLWHGZBHFZXPUUIUUKBSUUIYBTWHAHZFZGUUKWGWHATUDYB
    XLUUNWHYMWHATUJUKUHUIUULYNYRGXPXLWHBSUDYNXLYRXOYPUUGUKUHUHZRXEUUJWIABTSUCZRUHUHUHULULWKXGTSWJUBR
    UHUHUMUNUOAWIVTWDKZKZBHIZLZWKWFKZMUPUUSWNUPCFZUPDFZKZGZWLUVBGZWMUVCGZKZKZUPMUUSUAFZWLUVBWMUVCUQU
    VIUPMUURAHZFZBHFZUVJUVMUVIUVMUPWNWHGZWLVSGZWMWCGZKZKZBHFZUVIUVLUVRBUPUVLMUUHFZMUUQAHZFZKUVRWIUUQ
    AMUEUVTUVNUWBUVQUVTMYAFZMUUMFZGUVNWGWHAMUDUWCWNUWDWHUWCMYGFZMYIFZKWNVRWBAMUEUWEWLUWFWMAMCUFZAMDU
    FZUGUHWHAMUJUKUHUWBMVTAHZFZMWDAHZFZKUVQVTWDAMUEUWJUVOUWLUVPUWJUWEMVSAHZFZGUVOVRVSAMUDUWEWLUWNVSU
    WGVSAMUJUKUHUWLUWFMWCAHZFZGUVPWBWCAMUDUWFWMUWPWCUWHWCAMUJUKUHUGUHUGUHUIUVSUPUVNBHFZUPUVQBHFZKUVI
    UVNUVQBUPUEUWQUVEUWRUVHUWQUPWNBHFZUPYQFZGUVEWNWHBUPUDUWSWNUWTUVDWNBUPUJUWTUPUUAFZUPUUCFZKUVDVSWC
    BUPUEUXAUVBUXBUVCBUPCUFZBUPDUFZUGUHUKUHUWRUPUVOBHFZUPUVPBHFZKUVHUVOUVPBUPUEUXEUVFUXFUVGUXEUPWLBH
    FZUXAGUVFWLVSBUPUDUXGWLUXAUVBWLBUPUJUXCUKUHUXFUPWMBHFZUXBGUVGWMWCBUPUDUXHWMUXBUVCWMBUPUJUXDUKUHU
    GUHUGUHUHRUVJUVMUURABMUPUCRUHUNURWJAUUQBHIZJZWKUXILZKZKUUTUVAKWJUXIUSUXJUUTUXLUVAUXJTXESTUXIUAFZ
    KZSHIZLZUUTTSWJUXIUTUXPVAVBUXOUAFZVAHNZVBHNZUUTVBVAUXOUBUXSVAVBUUSUAFZVAHNZVBHNZUUTUXRUYAVBUXQUX
    TVAUXQVAVBUXNTHFZSHFZUXTUXNTSVBVAUCUYDVBCFZVBDFZKZVACFZVADFZKZGZUYEUYHGZUYFUYIGZKZKZUXTUYDVAUYGX
    OGZUYEXMGZUYFXNGZKZKZSHFZUYOUYCUYTSVAUYCVBXETHFZVBUXMTHFZKUYTXEUXMTVBUEVUBUYPVUCUYSVUBVBUUJTHFZU
    YPXEUUJTVBUUPUIVUDVBXPTHFZUYPUUJXPTVBUUOUIVUEVBXLTHZFZVBXOTHFZGUYPXLXOTVBUDVUGUYGVUHXOVUGVBXJTHZ
    FZVBXKTHZFZKUYGXJXKTVBUEVUJUYEVULUYFTVBCUFZTVBDUFZUGUHXOTVBUJUKUHUHUHVUCVBSTUWAFZBHFZTHFZUYSUXMV
    UPTVBUUQABTSUCUIVUQVBXJXMGZXKXNGZKZTHZFZUYSVUPVUTTVBVUPSXJVSGZXKWCGZKZBHFZVUTVUOVVEBSVUOTUWIFZTU
    WKFZKVVEVTWDATUEVVGVVCVVHVVDVVGYHTUWMFZGVVCVRVSATUDYHXJVVIVSYKVSATUJUKUHZVVHYJTUWOFZGVVDWBWCATUD
    YJXKVVKWCYLWCATUJUKUHZUGUHUIVVFSVVCBHFZSVVDBHFZKVUTVVCVVDBSUEVVMVURVVNVUSVVMSXJBHFZUUBGVURXJVSBS
    UDVVOXJUUBXMXJBSUJUUEUKUHZVVNSXKBHFZUUDGVUSXKWCBSUDVVQXKUUDXNXKBSUJUUFUKUHZUGUHUHUIVVBVBVURTHZFZ
    VBVUSTHZFZKUYSVURVUSTVBUEVVTUYQVWBUYRVVTVUJVBXMTHZFZGUYQXJXMTVBUDVUJUYEVWDXMVUMXMTVBUJUKUHZVWBVU
    LVBXNTHZFZGUYRXKXNTVBUDVULUYFVWGXNVUNXNTVBUJUKUHZUGUHZUHUHZUGUHUIVUAVAUYPSHFZVAUYSSHZFZKUYOUYPUY
    SSVAUEVWKUYKVWMUYNVWKVAUYGSHFZVAXOSHFZGUYKUYGXOSVAUDVWNUYGVWOUYJUYGSVAUJVWOVAXMSHFZVAXNSHFZKUYJX
    MXNSVAUEVWPUYHVWQUYISVACUFZSVADUFZUGUHUKUHVWMVAUYQSHFZVAUYRSHFZKUYNUYQUYRSVAUEVWTUYLVXAUYMVWTVAU
    YESHFZVWPGUYLUYEXMSVAUDVXBUYEVWPUYHUYESVAUJVWRUKUHVXAVAUYFSHFZVWQGUYMUYFXNSVAUDVXCUYFVWQUYIUYFSV
    AUJVWSUKUHUGUHZUGUHUHUYOVAVBUVKFZBHFZUXTVXFUYOVXFVAUYGWHGZUYEVSGZUYFWCGZKZKZBHFZUYOVXEVXKBVAVXEV
    BUUHFZVBUWAFZKVXKWIUUQAVBUEVXMVXGVXNVXJVXMVBYAFZVBUUMFZGVXGWGWHAVBUDVXOUYGVXPWHVXOVBYGFZVBYIFZKU
    YGVRWBAVBUEVXQUYEVXRUYFAVBCUFZAVBDUFZUGUHWHAVBUJUKUHVXNVBUWIFZVBUWKFZKVXJVTWDAVBUEVYAVXHVYBVXIVY
    AVXQVBUWMFZGVXHVRVSAVBUDVXQUYEVYCVSVXSVSAVBUJUKUHZVYBVXRVBUWOFZGVXIWBWCAVBUDVXRUYFVYEWCVXTWCAVBU
    JUKUHZUGUHUGUHUIVXLVAVXGBHFZVAVXJBHFZKUYOVXGVXJBVAUEVYGUYKVYHUYNVYGVAUYGBHFZVAYQFZGUYKUYGWHBVAUD
    VYIUYGVYJUYJUYGBVAUJVYJVAUUAFZVAUUCFZKUYJVSWCBVAUEVYKUYHVYLUYIBVACUFZBVADUFZUGUHUKUHVYHVAVXHBHFZ
    VAVXIBHFZKUYNVXHVXIBVAUEVYOUYLVYPUYMVYOVAUYEBHFZVYKGUYLUYEVSBVAUDVYQUYEVYKUYHUYEBVAUJVYMUKUHZVYP
    VAUYFBHFZVYLGUYMUYFWCBVAUDVYSUYFVYLUYIUYFBVAUJVYNUKUHZUGUHUGUHUHRUXTVXFUURABVBVAUCRUHUHUHULULUUT
    UYBVBVAUUSUBRUHUHUHWKWKUXKWFWKVCUXKUXMSHNZTHZNZWFTSUXIUBWUCTSTWAUAFZSTWEUAFZKZSHIZLZWFWUCVAVBWUG
    UAFZVAHNZVBHNZWUHWUCVWLNZVBHNZWUKWUAWULTVBVBWUBFVUCSHNWULUXMTVBSVDVUCUYSSVWJULUHVEWULWUJVBWULUYN
    VAHNZWUJUYSUYNSVAVXDVEZUYNWUIVAUYNVAVBWUFTHFZSHFZWUIWUQUYNWUQVWMUYNWUPUYSSVAWUPVBWUDTHFZVBWUETHF
    ZKUYSWUDWUETVBUEWURUYQWUSUYRWURVBSVVGBHFZTHFZUYQWUDWUTTVBVTABTSUCUIWVAVVTUYQWUTVURTVBWUTVVMVURVV
    GVVCBSVVJUIVVPUHUIVWEUHUHWUSVBSVVHBHFZTHFZUYRWUEWVBTVBWDABTSUCUIWVCVWBUYRWVBVUSTVBWVBVVNVUSVVHVV
    DBSVVLUIVVRUHUIVWHUHUHUGUHUIVXDUHRWUIWUQWUFTSVBVAUCRUHULUHULUHWUHWUKVBVAWUGUBRUHWFWUHTSWAWEUTRUH
    UHUGUGUNVFVGWFYANZKWFVQKWFVHYABVSVICFZGZVIHIZBWCVIDFZGZVIHIZJZVHCFZVHDFZKZKWFVHYAFZKWVKWVLWVLGZW
    VMWVMGZKZWVNBWVFWVIKZVIHIZLZVHVHWVTUAFZKWVKWVRKVHVHWVTVJWWAWVKWWBWVRWWASTWVTUAFZSHNZTHZNZWVKTSWV
    TUBWWFTSTWVGUAFZSTWVJUAFZKZSHIZLZWVKWWFVAVBWWJUAFZVAHNZVBHZNZWWKWWFWUMWWOWWDWULTVBVBWWEFVBWWCTHF
    ZSHNWULWWCTVBSVDWWPUYSSWWPVBSTWVSBHZFZVIHFZTHFZUYSWWCWWSTVBWVSBVITSUCUIWWTVVBUYSWWSVUTTVBWWSSXJW
    VEGZXKWVHGZKZVIHFZVUTWWRWXCVISWWRTWVFBHZFZTWVIBHZFZKWXCWVFWVIBTUEWXFWXAWXHWXBWXFTUUAFZTWVEBHZFZG
    WXAVSWVEBTUDWXIXJWXKWVEBTCUFWVEBTUJUKUHZWXHTUUCFZTWVHBHZFZGWXBWCWVHBTUDWXMXKWXOWVHBTDUFWVHBTUJUK
    UHZUGUHUIWXDSWXAVIHFZSWXBVIHFZKVUTWXAWXBVISUEWXQVURWXRVUSWXQSXJVIHFZSWVEVIHZFZGVURXJWVEVISUDWXSX
    JWYAXMXJVISUJVISCUFUKUHZWXRSXKVIHFZSWVHVIHZFZGVUSXKWVHVISUDWYCXKWYEXNXKVISUJVISDUFUKUHZUGUHUHUIV
    WIUHUHULUHVEWULWWMVBWULWUNWWMWUOUYNWWLVAUYNVAVBWWITHFZSHFZWWLWYHUYNWYHVWMUYNWYGUYSSVAWYGVBWWGTHF
    ZVBWWHTHFZKUYSWWGWWHTVBUEWYIUYQWYJUYRWYIVBSWXFVIHFZTHFZUYQWWGWYKTVBWVFBVITSUCUIWYLVVTUYQWYKVURTV
    BWYKWXQVURWXFWXAVISWXLUIWYBUHUIVWEUHUHWYJVBSWXHVIHFZTHFZUYRWWHWYMTVBWVIBVITSUCUIWYNVWBUYRWYMVUST
    VBWYMWXRVUSWXHWXBVISWXPUIWYFUHUIVWHUHUHUGUHUIVXDUHZRWWLWYHWWITSVBVAUCZRUHULUHULUHWWKWWOVBVAWWJUB
    ZRUHWVKWWKTSWVGWVJUTZRUHUHWWBVHVHWWQFZVIHFZWVRWVSBVIVHVHUCWYTVHWVLWVEGZWVMWVHGZKZVIHFZWVRWYSXUCV
    IVHWYSVHWXEFZVHWXGFZKXUCWVFWVIBVHUEXUEXUAXUFXUBXUEVHUUAFZVHWXJFZGXUAVSWVEBVHUDXUGWVLXUHWVEBVHCUF
    WVEBVHUJUKUHXUFVHUUCFZVHWXNFZGXUBWCWVHBVHUDXUIWVMXUJWVHBVHDUFWVHBVHUJUKUHUGUHUIXUDVHXUAVIHFZVHXU
    BVIHFZKWVRXUAXUBVIVHUEXUKWVPXULWVQXUKVHWVLVIHFZVHWXTFZGWVPWVLWVEVIVHUDXUMWVLXUNWVLWVLVIVHUJVIVHC
    UFUKUHXULVHWVMVIHFZVHWYDFZGWVQWVMWVHVIVHUDXUOWVMXUPWVMWVMVIVHUJVIVHDUFUKUHUGUHUHUHUGUNWVPWVLWVQW
    VMWVLWVPWVLVKUOWVMWVQWVMVKVLVMVGWVKWFWVNWVOWVKWWKWFWYRWWKWWOWFWYQWWOVBVAVBWAUAFZVAVBWEUAFZKZVAHI
    ZLZWFWWOSTXUTUAFZSHNZTHZNZXVAWWOVNCFZXMGZVNDFZXNGZKZSHZNZVNHNZXVEWWOXVFUYHGZXVHUYIGZKZVAHNZVNHNX
    VMWWMXVQVBVNVNWWNFVNWWLVBHFZVAHNXVQWWLVBVNVAVDXVRXVPVAXVRVNWYHVBHFZXVPWWLWYHVBVNWYPUIXVSVNUYNVBH
    FZXVPWYHUYNVBVNWYOUIXVTVNUYLVBHZFZVNUYMVBHZFZKXVPUYLUYMVBVNUEXWBXVNXWDXVOXWBVNUYEVBHZFZVNUYHVBHZ
    FZGXVNUYEUYHVBVNUDXWFXVFXWHUYHVBVNCUFUYHVBVNUJUKUHXWDVNUYFVBHZFZVNUYIVBHZFZGXVOUYFUYIVBVNUDXWJXV
    HXWLUYIVBVNDUFUYIVBVNUJUKUHUGUHUHUHULUHVEXVQXVLVNXVLXVQXVJXVPSVAVAXVKFVAXVGSHFZVAXVISHFZKXVPXVGX
    VISVAUEXWMXVNXWNXVOXWMVAXVFSHFZVWPGXVNXVFXMSVAUDXWOXVFVWPUYHXVFSVAUJVWRUKUHXWNVAXVHSHFZVWQGXVOXV
    HXNSVAUDXWPXVHVWQUYIXVHSVAUJVWSUKUHUGUHVERULUHXVEXVMXVCXVLTVNVNXVDFVNXVBTHFZSHNXVLXVBTVNSVDXWQXV
    JSXWQVNSTXUSVBHFZVAHFZTHFZXVJXVBXWSTVNXUSVBVATSUCUIXWTVNVVAFZXVJXWSVUTTVNXWSSXJUYHGZXKUYIGZKZVAH
    FZVUTXWRXXDVASXWRTXUQVBHFZTXURVBHFZKXXDXUQXURVBTUEXXFXXBXXGXXCXXFTVAVYABHFZVBHFZXXBXUQXXHVBTVTAB
    VBVAUCUIXXITXWAFZXXBXXHUYLVBTXXHVYOUYLVYAVXHBVAVYDUIVYRUHUIXXJTXWEFZTXWGFZGXXBUYEUYHVBTUDXXKXJXX
    LUYHVBTCUFUYHVBTUJUKUHUHUHXXGTVAVYBBHFZVBHFZXXCXURXXMVBTWDABVBVAUCUIXXNTXWCFZXXCXXMUYMVBTXXMVYPU
    YMVYBVXIBVAVYFUIVYTUHUIXXOTXWIFZTXWKFZGXXCUYFUYIVBTUDXXPXKXXQUYIVBTDUFUYIVBTUJUKUHUHUHUGUHUIXXES
    XXBVAHFZSXXCVAHFZKVUTXXBXXCVASUEXXRVURXXSVUSXXRSXJVAHFZSUYHVAHFZGVURXJUYHVASUDXXTXJXYAXMXJVASUJV
    ASCUFUKUHXXSSXKVAHFZSUYIVAHFZGVUSXKUYIVASUDXYBXKXYCXNXKVASUJVASDUFUKUHUGUHUHUIXXAVNVVSFZVNVWAFZK
    XVJVURVUSTVNUEXYDXVGXYEXVIXYDVNVUIFZVNVWCFZGXVGXJXMTVNUDXYFXVFXYGXMTVNCUFXMTVNUJUKUHXYEVNVUKFZVN
    VWFFZGXVIXKXNTVNUDXYHXVHXYIXNTVNDUFXNTVNUJUKUHUGUHUHUHULUHVERUHXVAXVETSXUTUBRUHWFXVAVBVAWAWEUTRU
    HUHUHWVOWVNWVOVHYGFZVHYIFZKWVNVRWBAVHUEXYJWVLXYKWVMAVHCUFAVHDUFUGUHRUGUNVOWFWFWVDVQWFVCWVDVUFNZV
    QXYLWVDXLWGTAAVUFFAVUIFZAVUKFZKWGXJXKTAUEXYMVRXYNWBTACUFTADUFUGUHVERVQXYLTCDQRUHUGUNVP $.
$}

$( q11_6: PM *11.6, Vol. I (1910) p. 165; Lean PM.q11_6 at ind, ind. $)
${
  $d ch i $.
  $d ch j $.
  $d ch k $.
  $d ch m $.
  $d ch n $.
  $d ch t $.
  $d ch u $.
  $d ch v $.
  $d ch w $.
  $d ch x $.
  $d ch y $.
  $d ch z $.
  $d i j $.
  $d i ph2 $.
  $d i ps $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j ph2 $.
  $d j ps $.
  $d j u $.
  $d j v $.
  $d j w $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k m $.
  $d k n $.
  $d k ph2 $.
  $d k ps $.
  $d k u $.
  $d k v $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d m n $.
  $d m ph2 $.
  $d m ps $.
  $d m u $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d n ph2 $.
  $d n ps $.
  $d n u $.
  $d n v $.
  $d n x $.
  $d n y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps w $.
  $d ps x $.
  $d ps y $.
  $d ps z $.
  $d t u $.
  $d t w $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v x $.
  $d v y $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_6 $p |- ( ( ex ( \ x . ( ( ex ( \ y . ( ( ( ph2 x ) y ) /\ ( ps y ) ) ) ) /\ ( ch x ) ) ) ) <-> ( ex ( \ y . ( ( ex ( \ x . ( ( ( ph2 x ) y ) /\ ( ch x ) ) ) ) /\ ( ps y ) ) ) ) ) $=
    ( tap2 wap wa tlam wex v.v wb qex_and_perm v.j wn wall df-ex bt-and0 cv-bap0 cv-and
    cv-trans cv-red0 cv-bvac0 cv-sym cv-neg cv-all0 cv-refl cv-iff cv-mp qiffSymm cv-bneg0
    cv-ball00 cv-bap2a q10_11_281 tlam2 wex2 v.u q11_23 v.k df-ex2 v.m v.n cv-bl2 cv-cbv0 v.z
    v.w wall2 v.t t4_32 t4_2 t4_3 qandI t4_38 ax-mp qiffTrans bt-iff0 q11_11 wfiff2 wi q11_341
    df-fiff2 df-all2 cv-imp v.i )
    BAEFZGZBCGZHZBIZJZADGZHAIZJWHWKHZBIZJZAIZJZWFWKHZAIZJZWGHBIZJZKWLWPBKEFZGZWGHZBIZJZKDGZHZXEXHHBI
    ZJZLKWLGZKWPGZLXKXIAXFGZXHHAIZJZXILXKXILXHAXFMXPXKXIXIXPNXOGZOZNIPZOZXKNXOQXTNXJGZOZNIPZOZXKXSYC
    XRYBNXQYAXQNXCGZNCGZHZXHHZYAXQNXNAIGZNXHAIGZHYHXNXHANRYIYGYJXHYINAXCGZACGZHZAIGZYGXNYMANXNAXDBIZ
    GZAWGBIZGZHYMXDWGBARYPYKYRYLBAXCSBACSTUAUBYNNYKAIGZNYLAIGZHYGYKYLANRYSYEYTYFANXCSANCSTUAUAXHANUC
    TUAYAYHYANXFGZNXHBIGZHYHXEXHBNRUUAYGUUBXHUUANYOGZNYQGZHYGXDWGBNRUUCYEUUDYFBNXCSBNCSZTUAZXHBNUCTU
    AZUDUAUEUFUEXKYDNXJQZUDUAUAXIUGUHUIUJXIXLXKXMXIYGOZNIPZOZXHHZXLXGUUKXHXHXGUUAOZNIPZOUUKNXFQUUNUU
    JUUMUUINUUAYGUUFUEUFUEUAXHUGTXLUULXLKWJAIGZKWKAIZGZHUULWJWKAKRUUOUUKUUQXHUUOKNWIGZOZNIPZOZAIGZUU
    KWJUVAAKNWIQUBUVBKUUTAIGZOUUKUUTAKUKUVCUUJUVCKUUSAIGZNIPUUJUUSAKNULUVDUUINUVDKUURAIGZOUUIUURAKUK
    UVEYGUVEKNWEGZYFHZAIZGZYGUURUVGAKUURNWFBIZGZUUDHUVGWFWGBNRUVKUVFUUDYFBNWESZUUETUAZUBUVIKUVFAIZGZ
    KYFAIZGZHYGUVFYFAKRUVOYEUVQYFANKEUMYFAKUCTUAZUAUEUAUFUAUEUAUAAKDSZTUAUDUAXKYHOZNIPZOZXMXKYDUWBUU
    HYCUWAYBUVTNYAYHUUGUEUFUEUAXMUWBXMKNWNGZOZNIPZOZAIZGZUWBWOUWFAKNWNQZUBUWHKUWEAIZGZOUWBUWEAKUKUWK
    UWAUWKKUWDAIZGZNIPUWAUWDAKNULUWMUVTNUWMKUWCAIZGZOUVTUWCAKUKUWOYHUWOKUVGWKHZAIZGZYHUWCUWPAKUWCUUR
    NWKBIZGZHUWPWHWKBNRUURUVGUWTWKUVMWKBNUCZTUAZUBUWRUVIUUQHYHUVGWKAKRUVIYGUUQXHUVRUVSTUAUAUEUAUFUAU
    EUAUAUDUAUHUIUNWQBWMAIUOZUPZXBUQKUQEFGZKCGZHZUQDGZHZKIUOZUPZBBAUXJFGZAIUOZUPZLWQUXDLABUXJURUXKWQ
    UXNUXDUXKUSNUXJFGZUSIZJZNIZJZWQNUSUXJUTUXSVAUXRGZOZVAIPZOZWQVAUXRQUYCVAWPGZOZVAIPZOZWQUYBUYFUYAU
    YEVAUXTUYDUXTVBVAEFZGZVBCGZHZVADGZHZOZVBIPZOZUYDUXTVAVAUXPGZOZVAIZPZOZNIGZUYPUXQVUANVAVAUXPQUBVU
    BVAUYTNIGZOUYPUYTNVAUKVUCUYOVUCVAVBNEFZGZUYJHZNDGZHZOZVBIPZNIGZUYOUYTVUJNVAUYRVUIVAVBVBUYSGVBUYQ
    VAIGZOVUIUYQVAVBUKVULVUHVULVBVAVUDGZVACGZHZVUGHZVAIGZVUHUYQVUPVAVBUYQVAUSNUXIUQIZGZKIGZUSIGZVUPU
    XOVUTUSVAUXIUQKNUSVCUBVVAVAUSVUDGZUSCGZHZVUGHZUSIZGZVUPVUTVVEUSVAVUTUSKVUDGZUXFHZVUGHZKIGZVVEVUS
    VVJKUSVUSNUXGUQIZGZNUXHUQIZGZHVVJUXGUXHUQNRVVMVVIVVOVUGVVMNUXEUQIZGZNUXFUQIZGZHVVIUXEUXFUQNRVVQV
    VHVVSUXFUQKNEUMUXFUQNUCTUAUQNDSTUAUBVVKUSVVIKIGZUSVUGKIGZHVVEVVIVUGKUSRVVTVVDVWAVUGVVTUSVVHKIGZU
    SUXFKIZGZHVVDVVHUXFKUSRVWBVVBVWDVVCKUSVUDSKUSCSTUAVUGKUSUCTUAUAUBVVGVAVVDUSIZGZVAVUGUSIZGZHVUPVV
    DVUGUSVARVWFVUOVWHVUGVWFVAVVBUSIZGZVAVVCUSIZGZHVUOVVBVVCUSVARVWJVUMVWLVUNUSVAVUDSUSVACSTUAVUGUSV
    AUCTUAUAUAUBVUQVBVUOVAIGZVBVUGVAIGZHVUHVUOVUGVAVBRVWMVUFVWNVUGVWMVBVUMVAIGZVBVUNVAIZGZHVUFVUMVUN
    VAVBRVWOVUEVWQUYJVAVBVUDSVAVBCSTUAVUGVAVBUCTUAZUAUEUAVDUBVUKVAVUINIZGZVBIPUYOVUINVAVBULVWTUYNVBV
    WTVAVUHNIGZOUYNVUHNVAUKVXAUYMVXAVAVUFNIGZVAVUGNIZGZHUYMVUFVUGNVARVXBUYKVXDUYLVXBVAVUENIGZVAUYJNI
    GZHUYKVUEUYJNVARVXEUYIVXFUYJNVBVAEUMUYJNVAUCTUANVADSTUAUEUAUFUAUAUEUAUAUYPNUYHGZYFHZUYLHZOZNIZPZ
    OZUYDUYOVXLVXLUYOVXJUYNNVBVBVXKGVBVXINIGZOUYNVXINVBUKVXNUYMVXNVBVXHNIGZVBUYLNIGZHUYMVXHUYLNVBRVX
    OUYKVXPUYLVXOVBVXGNIGZVBYFNIZGZHUYKVXGYFNVBRVXQUYIVXSUYJNVBUYHSNVBCSTUAUYLNVBUCTUAUEUAVDUDUEUYDV
    XMUYDVAUWGGZVXMWOUWFAVAUWIUBVXTVAUWJGZOVXMUWEAVAUKVYAVXLVYAVAUWLGZNIPVXLUWDAVANULVYBVXJNVYBVAUWN
    GZOVXJUWCAVAUKVYCVXIVYCVAUWQGZVXIUWCUWPAVAUXBUBVYDVAUVHGZVAUUPGZHVXIUVGWKAVARVYEVXHVYFUYLVYEVAUV
    NGZVAUVPGZHVXHUVFYFAVARVYGVXGVYHYFANVAEUMYFAVAUCTUAAVADSTUAUAUEUAUFUAUEUAUAUDUAUAUEUFUEWQUYGVAWP
    QUDUAUAUAUXNUSNUXMFGZUSIZJZNIZJZUXDNUSUXMUTVYMVAVYLGZOZVAIZPZOZUXDVAVYLQVYRNVAUXCFGZNIZJZVAIZJZU
    XDVYRUSWUBGZOZUSIZPZOZWUCVYQWUGVYQVWSPZOZOZVBIPZWUGVYOWUKVAVBVBVYPGVBVYNVAIGZOWUKVYNVAVBUKWUMWUJ
    WUMVBVAVBEFZGZVUNHZVBDGZHZOZVBIZPZOZVAIGZWUJVYNWVBVAVBVYNVAVAVYJGZOZVAIZPZOZNIGZWVBVYKWVHNVAVAVY
    JQUBWVIVAWVGNIGZOWVBWVGNVAUKWVJWVAWVJVANWUNGZYFHZWUQHZOZVBIPZNIGZWVAWVGWVONVAWVEWVNVAVBVBWVFGVBW
    VDVAIGZOWVNWVDVAVBUKWVQWVMWVQVBVXIVAIGZWVMWVDVXIVAVBWVDVAUSNUXLBIGZAIGZUSIGZVXIVYIWVTUSVAUXLBANU
    SVCUBWWAVANUSEFZGZYFHZUSDGZHZUSIGZVXIWVTWWFUSVAWVTUSUWQGZWWFWVSUWPAUSWVSNBAVURGZKIGZBIGZUWPUXLWW
    JBNUXIUQKABVCUBWWKUWCUWPWWJWMBNWWJBKWEGZUXFHZWKHZKIGZWMWWIWWNKBWWIAVVLGZAVVNGZHWWNUXGUXHUQARWWPW
    WMWWQWKWWPAVVPGZAVVRGZHWWMUXEUXFUQARWWRWWLWWSUXFUQKAEUMUXFUQAUCTUAUQADSTUAUBWWOBWWMKIGZBWKKIGZHW
    MWWMWKKBRWWTWHWXAWKWWTBWWLKIGZBVWCGZHWHWWLUXFKBRWXBWFWXCWGKBWESKBCSTUAWKKBUCTUAUAUBUXBUAUAUBWWHU
    SUVHGZUSUUPGZHWWFUVGWKAUSRWXDWWDWXEWWEWXDUSUVNGZUSUVPGZHWWDUVFYFAUSRWXFWWCWXGYFANUSEUMZYFAUSUCZT
    UAAUSDSZTUAUAUBWWGVAWWDUSIGZVAWWEUSIZGZHVXIWWDWWEUSVARWXKVXHWXMUYLWXKVAWWCUSIGZVAYFUSIGZHVXHWWCY
    FUSVARWXNVXGWXOYFUSNVAEUMZYFUSVAUCZTUAUSVADSZTUAUAUAUBWVRVBVXHVAIGZVBUYLVAIGZHWVMVXHUYLVAVBRWXSW
    VLWXTWUQWXSVBVXGVAIGZVBYFVAIGZHWVLVXGYFVAVBRWYAWVKWYBYFVANVBEUMZYFVAVBUCZTUAVAVBDSZTUAUAUEUAVDUB
    WVPVAWVNNIGZVBIPWVAWVNNVAVBULWYFWUSVBWYFVAWVMNIGZOWUSWVMNVAUKWYGWURWYGVAWVLNIGZVAWUQNIGZHWURWVLW
    UQNVARWYHWUPWYIWUQWYHVAWVKNIGZVAVXRGZHWUPWVKYFNVARWYJWUOWYKVUNNVAWUNSZNVACSZTUAWUQNVAUCZTUAUEUAU
    FUAUAUEUAUAUBWVCVBWVAVAIZGZOWUJWVAVAVBUKWYPWUIWYPVBVUPOZNIPZVAIGZWUIWVAWYRVAVBWUSWYQVBNNWUTGNWUR
    VBIGZOWYQWURVBNUKWYTVUPWYTNWUPVBIGZNWUQVBIZGZHVUPWUPWUQVBNRXUAVUOXUCVUGXUANWUOVBIZGZNVUNVBIZGZHV
    UOWUOVUNVBNRXUEVUMXUGVUNVBVANEUMVUNVBNUCTUAVBNDSZTUAUEUAVDUBWYSVBWYQVAIGZNIPWUIWYQVAVBNULXUIVUIN
    XUIVUQOVUIVUPVAVBUKVUQVUHVWRUEUAUFUAUAUEUAUAUEUAVDWUGWULWUEWUKUSVBVBWUFGVBWUDUSIGZOWUKWUDUSVBUKX
    UJWUJXUJVBUSWUNGZVVCHZWUQHZOZVBIZPZOZUSIGZWUJWUDXUQUSVBWUDUSUSVYTGZOZUSIZPZOZVAIGZXUQWUAXVCVAUSU
    SVYTQUBXVDUSXVBVAIGZOXUQXVBVAUSUKXVEXUPXVEUSWYOGZXUPXVBWVAVAUSXUTWUSUSVBVBXVAGVBXUSUSIGZOWUSXUSU
    SVBUKXVGWURXVGVBVAWWBGZVUNHZWWEHZUSIGZWURXUSXVJUSVBXUSUSNVAWNGZAIGZNIGZXVJVYSXVMNUSWMBAVANVCUBXV
    NUSVUPNIGZXVJXVMVUPNUSXVMNVAWEGZVUNHZWKHZAIGZVUPXVLXVRANXVLVAWIGZVAUWSGZHXVRWHWKBVARXVTXVQXWAWKX
    VTVAUVJGZVAYQGZHXVQWFWGBVARXWBXVPXWCVUNBVAWESBVACSTUAWKBVAUCTUAUBXVSNXVQAIGZNUUPGZHVUPXVQWKANRXW
    DVUOXWEVUGXWDNXVPAIGZNVUNAIGZHVUOXVPVUNANRXWFVUMXWGVUNAVANEUMVUNANUCTUAANDSZTUAUAUBXVOUSVUONIGZU
    SVXCGZHXVJVUOVUGNUSRXWIXVIXWJWWEXWIUSVUMNIGZUSVUNNIGZHXVIVUMVUNNUSRXWKXVHXWLVUNNVAUSEUMVUNNUSUCT
    UANUSDSZTUAUAUAUBXVKVBXVIUSIGZVBWXLGZHWURXVIWWEUSVBRXWNWUPXWOWUQXWNVBXVHUSIGZVBVUNUSIGZHWUPXVHVU
    NUSVBRXWPWUOXWQVUNUSVAVBEUMVUNUSVBUCTUAUSVBDSTUAUAUEUAVDUBXVFUSWUSVAIGZVBIPXUPWUSVAUSVBULXWRXUNV
    BXWRUSWURVAIGZOXUNWURVAUSUKXWSXUMXWSUSWUPVAIGZUSWUQVAIGZHXUMWUPWUQVAUSRXWTXULXXAWUQXWTUSWUOVAIGZ
    USVWPGZHXULWUOVUNVAUSRXXBXUKXXCVVCVAUSWUNSVAUSCSTUAWUQVAUSUCTUAUEUAUFUAUAUEUAUAUBXURVBXUPUSIGZOW
    UJXUPUSVBUKXXDWUIXXDVBVVEOZNIPZUSIGZWUIXUPXXFUSVBXUNXXEVBNNXUOGNXUMVBIGZOXXEXUMVBNUKXXHVVEXXHNXU
    LVBIGZXUCHVVEXULWUQVBNRXXIVVDXUCVUGXXINXUKVBIGZNVVCVBIGZHVVDXUKVVCVBNRXXJVVBXXKVVCVBUSNEUMVVCVBN
    UCTUAXUHTUAUEUAVDUBXXGVBXXEUSIGZNIPWUIXXEUSVBNULXXLVUINXXLVBVVFGZOVUIVVEUSVBUKXXMVUHXXMVBVWEGZVB
    VWGGZHVUHVVDVUGUSVBRXXNVUFXXOVUGXXNVBVWIGZVBVWKGZHVUFVVBVVCUSVBRXXPVUEXXQUYJUSVBVUDSUSVBCSTUAVUG
    USVBUCTUAUEUAUFUAUAUEUAUAUEUAVDUDUAUEWUCWUHUSWUBQUDUAUXDWUCVANUXCUTUDUAUAUAUHUIUXDBWRWGHZAIZUOZU
    PZXBVEVEVFEFZGZVECGZHZVFDGZHZXYCXYFHZXYDHZLZVFIUOZVGZUXDXYALZUQVHXYKUQVHEFGZUQCGZHZVHDGZHZXYNXYQ
    HZXYOHZLZVHUQXYKFGZXYRXYNXYOXYQHZHZXYTXYNXYOXYQVIYUDXYNXYQXYOHZHZXYTXYNXYNLZYUCYUELZHYUDYUFLYUGY
    UHXYNVJXYOXYQVKVLXYNYUCXYNYUEVMVNXYTYUFXYNXYQXYOVIUJVOVOYUAVHUQXYJVEIZGZVFIGZYUBYUKYUAYUKVHUQXYB
    GZXYOHZXYFHZYULXYFHZXYOHZLZVFIGZYUAYUJYUQVFVHYUJUQXYGVEIZGZUQXYIVEIZGZLYUQXYGXYIVEUQVPYUTYUNYVBY
    UPYUTUQXYEVEIZGZUQXYFVEIZGZHYUNXYEXYFVEUQRYVDYUMYVFXYFYVDUQXYCVEIZGZUQXYDVEIZGZHYUMXYCXYDVEUQRYV
    HYULYVJXYOVEUQXYBSZVEUQCSZTUAXYFVEUQUCZTUAYVBUQXYHVEIZGZYVJHYUPXYHXYDVEUQRYVOYUOYVJXYOYVOYVHYVFH
    YUOXYCXYFVEUQRYVHYULYVFXYFYVKYVMTUAYVLTUAUHUAUBYURVHYUNVFIGZVHYUPVFIGZLYUAYUNYUPVFVHVPYVPXYRYVQX
    YTYVPVHYUMVFIGZVHXYFVFIZGZHXYRYUMXYFVFVHRYVRXYPYVTXYQYVRVHYULVFIGZVHXYOVFIGZHXYPYULXYOVFVHRYWAXY
    NYWBXYOVFUQVHEUMZXYOVFVHUCZTUAVFVHDSZTUAYVQVHYUOVFIGZYWBHXYTYUOXYOVFVHRYWFXYSYWBXYOYWFYWAYVTHXYS
    YULXYFVFVHRYWAXYNYVTXYQYWCYWETUAYWDTUAUHUAUAUDYUBYUKXYJVEVFUQVHVCUDUAUIVQUXCXXTVRZXYMVSXYLXYMVSU
    XCXXTVTYWGXYLXYMXYMYWGVEVFVEUXCFGZVFVEXXTFGZLZVFIUOZVGZXYLVEVFUXCXXTWAYWLUSNYWKFGZUSIPZNIPZXYLNU
    SYWKWBYWOUSNXYKFGZUSIPZNIPZXYLYWNYWQNYWMYWPUSYWMUSNYWJVEIGZVFIGZYWPYWJVEVFNUSVCYWTWWFWWCWWEHZYFH
    ZLZYWPYWTUSNXYBGZYFHZXYFHZYXDXYFHZYFHZLZVFIGZYXCYWSYXIVFUSYWSNYWHVEIGZNYWIVEIGZLYXIYWHYWIVENVPYX
    KYXFYXLYXHYXKNVFVEWNGZAIGZVEIGZYXFYWHYXNVENWMBAVEVFVCUBYXONYUSGZYXFYXNXYGVENYXNVFVEWEGZXYDHZWKHZ
    AIGZXYGYXMYXSAVFYXMVEWIGZVEUWSGZHYXSWHWKBVERYYAYXRYYBWKYYAVEUVJGZVEYQGZHYXRWFWGBVERYYCYXQYYDXYDB
    VEWESZBVECSZTUAWKBVEUCZTUAUBYXTVFYXRAIGZVFUUPGZHXYGYXRWKAVFRYYHXYEYYIXYFYYHVFYXQAIGZVFXYDAIGZHXY
    EYXQXYDAVFRYYJXYCYYKXYDAVEVFEUMZXYDAVFUCZTUAAVFDSZTUAUAUBYXPNYVCGZNYVEGZHYXFXYEXYFVENRYYOYXEYYPX
    YFYYONYVGGZNYVIGZHYXEXYCXYDVENRYYQYXDYYRYFVENXYBSZVENCSZTUAXYFVENUCZTUAZUAUAYXLNVFVEXXRBIZGZAIGZ
    VEIGZYXHYWIUUUEVENXXRBAVEVFVCUBUUUFNYVAGZYXHUUUEXYIVENUUUEVFYXQWKHZXYDHZAIGZXYIUUUDUUUIAVFUUUDVE
    WRBIZGZYYDHUUUIWRWGBVERUUULUUUHYYDXYDUUULYYCYYBHUUUHWFWKBVERYYCYXQYYBWKYYEYYGTUAYYFTUAUBUUUJVFUU
    UHAIGZYYKHXYIUUUHXYDAVFRUUUMXYHYYKXYDUUUMYYJYYIHXYHYXQWKAVFRYYJXYCYYIXYFYYLYYNTUAYYMTUAUAUBUUUGN
    YVNGZYYRHYXHXYHXYDVENRUUUNYXGYYRYFUUUNYYQYYPHYXGXYCXYFVENRYYQYXDYYPXYFYYSUUUATUAYYTTUAZUAUAUHUAU
    BYXJUSYXFVFIGZUSYXHVFIGZLYXCYXFYXHVFUSVPUUUPWWFUUUQYXBUUUPUSYXEVFIGZUSYVSGZHWWFYXEXYFVFUSRUUURWW
    DUUUSWWEUUURUSYXDVFIGZUSYFVFIGZHWWDYXDYFVFUSRUUUTWWCUUVAYFVFNUSEUMZYFVFUSUCZTUAVFUSDSZTUAUUUQUSY
    XGVFIGZUUVAHYXBYXGYFVFUSRUUVEYXAUUVAYFUUVEUUUTUUUSHYXAYXDXYFVFUSRUUUTWWCUUUSWWEUUVBUUVDTUAUUVCTU
    AUHUAZUAYXCUSNYUIGZVFIGZYWPUUVHYXCUUVHYXJYXCUUVGYXIVFUSUUVGYXPUUUGLYXIXYGXYIVENVPYXPYXFUUUGYXHUU
    UBUUUOUHUAUBUUVFUAUDYWPUUVHXYJVEVFNUSVCUDUAUAUAUFUFXYLYWRNUSXYKWBUDUAUAUAXYMUGWCUIVNXXSJZBIZJZXB
    LXYAXBLWDUUVJXAAWDXCGZXHHKIZGZWDCGZHAIZJZUUVMJZUUVOHZLWDUUVJGZWDXAGZLUUVOAUUVMMUUVQUUVTUUVSUUWAU
    UVQWDVUDGZVUGHZUUVOHZOZNIPZOZUUVTUUVQNUUVPGZOZNIPZOUUWGNUUVPQUUWJUUWFUUWIUUWENUUWHUUWDUUWHNUUVNA
    IGZNUUVOAIGZHUUWDUUVNUUVOANRUUWKUUWCUUWLUUVOUUWKNWDWEGZWKHZAIGZUUWCUUVNUUWNANUUVNAUUVLKIZGZAXHKI
    ZGZHUUWNUUVLXHKARUUWQUUWMUUWSWKKWDAEUMKADSTUAUBUUWONUUWMAIGZXWEHUUWCUUWMWKANRUUWTUUWBXWEVUGAWDNE
    UMXWHTUAUAUUVOANUCTUAUEUFUEUAUUVTUUWGUUVTWDNXXSGZOZNIZPZOZBIZGZUUWGUUVIUUXEBWDNXXSQZUBUUXGWDUUXD
    BIZGZOUUWGUUXDBWDUKUUXJUUWFUUXJWDUUXBBIGZNIPUUWFUUXBBWDNULUUXKUUWENUUXKWDUUXABIGZOUUWEUUXABWDUKU
    UXLUUWDUUXLWDBVUDGZVUGHZWGHZBIGZUUWDUUXAUUXOBWDUUXANWSGZNWGAIGZHUUXOWRWGANRUUXQUUXNUUXRWGUUXQNWF
    AIGZXWEHUUXNWFWKANRUUXSUUXMXWEVUGABNEUMXWHTUAZWGANUCTUAZUBUUXPWDUUXNBIGZWDYQGZHUUWDUUXNWGBWDRUUY
    BUUWCUUYCUUVOUUYBWDUUXMBIGZWDVUGBIGZHUUWCUUXMVUGBWDRUUYDUUWBUUYEVUGBWDVUDSVUGBWDUCTUAZBWDCSZTUAU
    AUEUAUFUAUEUAUAUDUAUUVSUUWCOZNIPZOZUUVOHZUUWAUUVRUUYJUUVOUUVOUUVRNUUVMGZOZNIPZOUUYJNUUVMQUUYNUUY
    IUUYMUUYHNUUYLUUWCUUYLNUUWPGZNUUWRGZHUUWCUUVLXHKNRUUYOUUWBUUYPVUGKWDNEUMKNDSTUAUEUFUEUAUUVOUGTUU
    WAUUYKUUWAWDWTBIGZUUYCHUUYKWTWGBWDRUUYQUUYJUUYCUUVOUUYQWDUUXQOZNIPZOZBIGZUUYJWTUUYTBWDNWSQUBUVUA
    WDUUYSBIGZOUUYJUUYSBWDUKUVUBUUYIUVUBWDUUYRBIGZNIPUUYIUUYRBWDNULUVUCUUYHNUVUCWDUUXQBIGZOUUYHUUXQB
    WDUKUVUDUUWCUVUDUUYBUUWCUUXQUUXNBWDUUXTUBUUYFUAUEUAUFUAUEUAUAUUYGTUAUDUAUHUIUNUUVKXYAXBXBUUVKNUU
    VJGZOZNIZPZOZXYANUUVJQUVUIUSNXXTFGZUSIZJZNIZJZXYAUVUIVAUVUMGZOZVAIPZOZUVUNUVUHUVUQUVUHXVHWWEHZVU
    NHZOZUSIPZOZOZVAIPUVUQUVUFUVVDNVAVAUVUGGVAUVUENIGZOUVVDUVUENVAUKUVVEUVVCUVVEVAYXBOZUSIPZOZNIGZUV
    VCUVUEUVVHNVAUVUENUUXFGZUVVHUUVIUUXEBNUUXHUBUVVJNUUXIGZOUVVHUUXDBNUKUVVKUVVGUVVKNBWWBGZWWEHZWGHZ
    OZUSIPZBIGZUVVGUUXDUVVPBNUUXBUVVONUSUSUUXCGUSUUXANIGZOUVVOUUXANUSUKUVVRUVVNUVVRUSUUXONIGZUVVNUUX
    AUUXONUSUUYAUBUVVSUSUUXNNIGZUSWGNIGZHUVVNUUXNWGNUSRUVVTUVVMUVWAWGUVVTUSUUXMNIGZXWJHUVVMUUXMVUGNU
    SRUVWBUVVLXWJWWENBUSEUMXWMTUAWGNUSUCTUAUAUEUAVDUBUVVQNUVVOBIGZUSIPUVVGUVVOBNUSULUVWCUVVFUSUVWCNU
    VVNBIGZOUVVFUVVNBNUKUVWDYXBUVWDNUVVMBIGZUUDHYXBUVVMWGBNRUVWEYXAUUDYFUVWENUVVLBIGZNWWEBIGZHYXAUVV
    LWWEBNRUVWFWWCUVWGWWEBNWWBSWWEBNUCTUAUUETUAUEUAUFUAUAUEUAUAUBUVVIVAUVVGNIGZOUVVCUVVGNVAUKUVWHUVV
    BUVWHVAUVVFNIGZUSIPUVVBUVVFNVAUSULUVWIUVVAUSUVWIVAYXBNIGZOUVVAYXBNVAUKUVWJUVUTUVWJVAYXANIGZWYKHU
    VUTYXAYFNVARUVWKUVUSWYKVUNUVWKVAWWCNIGZVAWWENIGZHUVUSWWCWWENVARUVWLXVHUVWMWWENVAWWBSWWENVAUCTUAW
    YMTUAUEUAUFUAUEUAUAUEUAVDUVVDUVUPVAUVVCUVUOUVVCWUOWUQHZVUNHZOZVBIZPZOZUVUOUVVBUVWRUVWRUVVBUVWPUV
    VAVBUSUSUVWQGUSUVWOVBIGZOUVVAUVWOVBUSUKUVWTUVUTUVWTUSUVWNVBIGZUSXUFGZHUVUTUVWNVUNVBUSRUVXAUVUSUV
    XBVUNUVXAUSXUDGZUSXUBGZHUVUSWUOWUQVBUSRUVXCXVHUVXDWWEVBVAUSEUMVBUSDSTUAVUNVBUSUCTUAUEUAVDUDUEUVU
    OUVWSUVUOVAVAUVUKGZOZVAIZPZOZNIGZUVWSUVULUVXINVAVAUVUKQUBUVXJVAUVXHNIGZOUVWSUVXHNVAUKUVXKUVWRUVX
    KVAWVKWUQHZYFHZOZVBIPZNIGZUVWRUVXHUVXONVAUVXFUVXNVAVBVBUVXGGVBUVXEVAIGZOUVXNUVXEVAVBUKUVXQUVXMUV
    XQVBVXGUYLHZYFHZVAIGZUVXMUVXEUVXSVAVBUVXEVAUSNUUUCGZAIGZUSIGZUVXSUVUJUVYBUSVAXXRBANUSVCUBUVYCVAY
    XBUSIGZUVXSUVYBYXBUSVAUVYBUSUVFWKHZYFHZAIGZYXBUVYAUVYFAUSUVYANUUUKGZUUDHUVYFWRWGBNRUVYHUVYEUUDYF
    UVYHUVKUWTHUVYEWFWKBNRUVKUVFUWTWKUVLUXATUAUUETUAUBUVYGUSUVYEAIGZWXGHYXBUVYEYFAUSRUVYIYXAWXGYFUVY
    IWXFWXEHYXAUVFWKAUSRWXFWWCWXEWWEWXHWXJTUAWXITUAUAUBUVYDVAYXAUSIGZWXOHUVXSYXAYFUSVARUVYJUVXRWXOYF
    UVYJWXNWXMHUVXRWWCWWEUSVARWXNVXGWXMUYLWXPWXRTUAWXQTUAUAUAUBUVXTVBUVXRVAIGZWYBHUVXMUVXRYFVAVBRUVY
    KUVXLWYBYFUVYKWYAWXTHUVXLVXGUYLVAVBRWYAWVKWXTWUQWYCWYETUAWYDTUAUAUEUAVDUBUVXPVAUVXNNIGZVBIPUVWRU
    VXNNVAVBULUVYLUVWPVBUVYLVAUVXMNIGZOUVWPUVXMNVAUKUVYMUVWOUVYMVAUVXLNIGZWYKHUVWOUVXLYFNVARUVYNUVWN
    WYKVUNUVYNWYJWYIHUVWNWVKWUQNVARWYJWUOWYIWUQWYLWYNTUAWYMTUAUEUAUFUAUAUEUAUAUDUAUEUFUAUEUVUNUVURVA
    UVUMQUDUAXYAUVUNNUSXXTUTUDUAUAXBUGUHUIVOVOVO $.
$}

$( q11_61: PM *11.61, Vol. I (1910) p. 166; Lean PM.q11_61 at ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i ph $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d j k $.
  $d j ph $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k ph $.
  $d k ps2 $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d u v $.
  $d x y $.
  q11_61 $p |- ( ( ex ( \ y . ( fimp ph ( \ x . ( ( ps2 x ) y ) ) ) ) ) -> ( fimp ph ( \ x . ( ex ( ps2 x ) ) ) ) ) $=
    ( v.u v.v tap2 wap tlam wfimp wex wi wall v.i v.t tlam2 q11_26 wn df-ex v.k v.j cv-bneg0
    cv-eta0 cv-red0 cv-ball00 cv-bl2 bt-imp0 cv-bvac0 cv-bap0 cv-imp cv-trans cv-bap2a cv-all0
    cv-cbv0 cv-neg df-fimp cv-sym cv-mp wb q10_37 cv-refl cv-iff qiffMp q10_11_27 qsyl )
    CEFDGZHFIZJZEIZKZCVFKZFIZJZLCBADGZHAIZJZBIZKZCVNKZAIZJZLVJECHZFEDGZHZLZFIZKZEIZMZVMFNOCHZNODGZHZ
    LZOIPZGZMZFIZKZEWOHZFIZKZEIMZLVJWILFEWNQWRVJXBWIWREWQHZRZEIZMZRZVJEWQSXGNVIHZRZNIZMZRZVJXFXKXFTC
    HZUATDGZHZLZTIMZRZUAIMZXKXDXREUAUAXEHUAXCEIHZRXRXCEUAUBXTXQXTUAUACHZEUADGZHZLZUAIZMZEIHZXQXCYFEU
    AXCEUAWOHZUAIMZFIHZYFWPYIFEUAWOUCUDYJEYHFIHZUAIMYFYHFEUAUEYKYDUAYKEUAFWMNIZHZOIZHZFIHZYDYHYOFEWM
    NOFUAUFUDYPEYAFYBHZLZFIHZYDYOYRFEYOUAWJFWKHZLZOIZHZYRYMUUAOUAYMFWJNIZHZFWLNIZHZLUUAWJWLNFUGUUEWJ
    UUGYTWJNFUHNFWKUIUJUKZUDUUCUAWJOIZHZUAYTOIZHZLYRWJYTOUAUGUUJYAUULYQOUACUIOFUADULUJUKUKUDYSEYAFIH
    ZEYQFIHZLYDYAYQFEUGUUMYAUUNYCYAFEUHFEYBUIUJUKUKUKUMUKUKUDYGUAXMEXNHZLZTIMZEIHZXQYFUUQEUAYDUUPUAT
    TYEHTYAUAIHZTYCUAIHZLUUPYAYCUATUGUUSXMUUTUUOUATCUIZUAETDULZUJUKUNUDUURUAUUPEIHZTIMXQUUPEUATUEUVC
    XPTUVCUAXMEIHZUAUUOEIHZLXPXMUUOEUAUGUVDXMUVEXOXMEUAUHEUAXNUIUJUKUMUKZUKUKUOUKUNXKXSXIXRNUAUAXJHU
    AXHNIHZRXRXHNUAUBUVGXQUVGUAYANYBHZLZUAIZMZNIHZXQXHUVKNUAXHNYAUAVGHZLZUAIZMZEIZHZUVKVHUVPENUACVGU
    PZUDUVRNUVNEIHZUAIMUVKUVNENUAUEUVTUVIUAUVTNYAEIHZNUVMEIHZLUVIYAUVMENUGUWAYAUWBUVHYAENUHUWBNYCEIH
    UVHUVMYCENFEUADULZUDENYBUIUKUJUKUMUKUKUDUVLUAXMNXNHZLZTIMZNIHZXQUVKUWFNUAUVIUWEUATTUVJHUUSTUVHUA
    IHZLUWEYAUVHUATUGUUSXMUWHUWDUVAUANTDULUJUKUNUDUWGUAUWENIHZTIMXQUWENUATUEUWIXPTUWIUAXMNIHZUAUWDNI
    HZLXPXMUWDNUAUGUWJXMUWKXOXMNUAUHNUAXNUIUJUKUMUKUKUKUOUKUNUQUKUOVJXLNVISUQUKUKXAWGEXAUAWTHZRZUAIM
    ZRZWGUAWTSUWOUAWFHZRZUAIMZRZWGUWNUWRUWMUWQUAUWLUWPWSWEFUAWSEYNHZWEWMNOFEUFUWTEUUBHZWEYMUUAOEUUHU
    DUXAEUUIHZEUUKHZLWEWJYTOEUGUXBWBUXCWDOECUIOFEDULUJUKUKUKUDUOUMUOWGUWSUAWFSZUQUKUKUMUJURWIFCHZVKL
    ZFIZMZLWIVMLOWHUXGUUAFIZKZWJWKKZLZLOWHHZOUXGHZLUXJUXLYLKZUXLUSUXJUXLUSWJNWKUTUXOUXJUXLUXLUXOYMRZ
    FIZMZRZUXJFYLSUXSNUXIHZRZNIZMZRZUXJUXRUYCUXRWJUAWKHZLZRZUAIMZUYCUXPUYGFUAUAUXQHUAYMFIHZRUYGYMFUA
    UBUYIUYFUYIUAUXIHZUYFYMUUAFUAUUHUDUYJUAWJFIZHZUAYTFIZHZLUYFWJYTFUAUGUYLWJUYNUYEWJFUAUHFUAWKUIUJU
    KZUKUOUKUNUYCUYHUYAUYGNUAUAUYBHUAUXTNIHZRUYGUXTNUAUBUYPUYFUYPUAYLHZUYFUXTWMNUAUXTNUYKHZNUYMHZLWM
    WJYTFNUGUYRWJUYSWLWJFNUHFNWKUIUJUKUDUYQUAUUDHZUAUUFHZLUYFWJWLNUAUGUYTWJVUAUYEWJNUAUHNUAWKUIUJUKU
    KUOUKUNUQUKUOUXJUYDNUXISUQUKUKUXLVAVBURVCUXJUXMUXLUXNUXJUYHRZUXMUXJUYJRZUAIMZRVUBUAUXISVUDUYHVUC
    UYGUAUYJUYFUYOUOUMUOUKUXMVUBUXMOUWSEIHZVUBWGUWSEOUXDUDVUEOUWREIHZRVUBUWREOUBVUFUYHVUFOUWQEIHZUAI
    MUYHUWQEOUAUEVUGUYGUAVUGOUWPEIHZRUYGUWPEOUBVUHUYFVUHOWBUAWCHZLZEIHZUYFUWPVUJEOUWPUAWBFIHZUAWDFIH
    ZLVUJWBWDFUAUGVULWBVUMVUIWBFUAUHFUAWCUIUJUKUDVUKOWBEIHZOVUIEIHZLUYFWBVUIEOUGVUNWJVUOUYEEOCUIEUAO
    DULUJUKUKUOUKUMUKUOUKUKUQUKUXLWJUYERZUAIMZRZLZUXNWJWJUXKVURWJVAUAWKSUJUXNVUSUXNOUXEFIZHZOVLHZLVU
    SUXEVKFOUGVVAWJVVBVURFOCUIVVBOUAVFHZRZUAIZMZRZFIZHZVURVKVVGFOUAVFSZUDVVIOVVFFIZHZRVURVVFFOUBVVLV
    UQVVLOVVDFIHZUAIMVUQVVDFOUAUEVVMVUPUAVVMOVVCFIHZRVUPVVCFOUBVVNUYEFUAODULUOUKUMUKUOUKUKUJUKUQUKUJ
    URVDWIWIUXHVMWIVAUXHYAUAVLHZLZUAIMZVMUXHYATYBHZRZTIMZRZLZUAIMVVQUXFVWBFUAUAUXGHUAVUTHZVVOLVWBUXE
    VKFUAUGVWCYAVVOVWAFUACUIVVOUAVVHHZVWAVKVVGFUAVVJUDVWDUAVVKHZRVWAVVFFUAUBVWEVVTVWEUATVFHZRZTIMZFI
    HZVVTVVFVWHFUAVVDVWGUATTVVEHTVVCUAIHZRVWGVVCUATUBVWJVWFUATVFUIUOUKUNUDVWIUAVWGFIHZTIMVVTVWGFUATU
    EVWKVVSTVWKUAVWFFIHZRVVSVWFFUAUBVWLVVRFTUADULUOUKUMUKUKUOUKUKZUJUKUNVWBVVPUAYAYAVWAVVOYAVAZVVOVW
    AVWMUQUJUMUKVMVVQUACVLUPZUQUKUJURVEVJVRVMWAVJUAVIHZRZUAIMZRZVRUAVISVWSUAVQHZRZUAIMZRZVRVWRVXBVWQ
    VXAUAVWPVWTVWPXQVWTVWPUAUVQHZXQVHUVPEUAUVSUDVXDUURXQUVPUUQEUAUVNUUPUATTUVOHUUSTUVMUAIHZLUUPYAUVM
    UATUGUUSXMVXEUUOUVAVXEUUTUUOUVMYCUATUWCUDUVBUKUJUKUNUDUVFUKUKVWTXQVWTUAYAUAVOHZLZUAIZMZBIHZXQVPV
    XIBUAUACVOUPUDVXJUAXMBXNHZLZTIMZBIHZXQVXIVXMBUAVXGVXLUATTVXHHUUSTVXFUAIHZLVXLYAVXFUATUGUUSXMVXOV
    XKUVAVXOTBYBHZUAIHVXKVXFVXPUATABUADULUDUABTDULUKUJUKUNUDVXNUAVXLBIHZTIMXQVXLBUATUEVXQXPTVXQUAXMB
    IHZUAVXKBIHZLXPXMVXKBUAUGVXRXMVXSXOXMBUAUHBUAXNUIUJUKUMUKUKUKUQUKUOUMUOVRVXCUAVQSUQUKUKVMVVQWAVW
    OVVQYAUAVTHZLZUAIMZWAVVPVYAUAYAYAVVOVXTVWNVVOVWAVXTVWMVXTVWAVXTUAUAVNHZRZUAIZMZRZAIHZVWAVSVYGAUA
    UAVNSUDVYHUAVYFAIHZRVWAVYFAUAUBVYIVVTVYIUATVNHZRZTIMZAIHZVVTVYFVYLAUAVYDVYKUATTVYEHTVYCUAIHZRVYK
    VYCUATUBVYNVYJUATVNUIUOUKUNUDVYMUAVYKAIHZTIMVVTVYKAUATUEVYOVVSTVYOUAVYJAIHZRVVSVYJAUAUBVYPVVRATU
    ADULUOUKUMUKUKUOUKUKUQUKUJUMWAVYBUACVTUPUQUKUKUJUR $.
$}

$( q11_62: PM *11.62, Vol. I (1910) p. 166; Lean PM.q11_62 at ind, ind. $)
${
  $d ch2 i $.
  $d ch2 j $.
  $d ch2 k $.
  $d ch2 m $.
  $d ch2 n $.
  $d ch2 o $.
  $d ch2 t $.
  $d ch2 u $.
  $d ch2 v $.
  $d ch2 x $.
  $d i j $.
  $d i ph $.
  $d i ps2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j o $.
  $d j ph $.
  $d j ps2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k m $.
  $d k n $.
  $d k o $.
  $d k ph $.
  $d k ps2 $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d m n $.
  $d m o $.
  $d m ph $.
  $d m ps2 $.
  $d m u $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d n o $.
  $d n ph $.
  $d n ps2 $.
  $d n u $.
  $d n v $.
  $d n x $.
  $d n y $.
  $d o ph $.
  $d o ps2 $.
  $d o u $.
  $d o v $.
  $d o x $.
  $d o y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d u v $.
  $d x y $.
  q11_62 $p |- ( ( fimp2 ( \ x . ( \ y . ( ( ph x ) /\ ( ( ps2 x ) y ) ) ) ) ch2 ) <-> ( fimp ph ( \ x . ( fimp ( ps2 x ) ( ch2 x ) ) ) ) ) $=
    ( v.u wap v.v tap2 wa tlam tlam2 wfimp2 wfimp wb wi wall2 v.i v.t t4_87 t3_26 ax-mp bt-iff0
    bt-imp0 bt-and0 cv-bap0 cv-bap2a cv-and cv-trans cv-imp cv-iff cv-red0 cv-bvac0 cv-sym
    cv-bl2 cv-mp q11_11 wall df-all2 v.j cv-ball00 cv-all0 cv-cbv0 wfiff2 q11_33 v.k df-fiff2
    v.n v.m cv-refl df-fimp2 q10_21 df-fimp q10_11_271 qiffTrans v.o )
    FFCGZHFDIZGZJZHKLZEMZCHDIZHEIZNZHKZNZOAACGZBADIZGZJZBKLZEMZCWIAEIZNZAKZNZOWBFVQVSHFEIZGZPZPZHKZL
    ZQZWGFVTWSPZHKLZQZXDOZWBXDOFXEXAOZHKLZQZXHRRCGZSRDIZGZJZSREIZGZPZXLXNXQPZPZOZSKLZQZXKHFYBHCGZFWC
    GZJZFWDGZPZYDYEYGPZPZOZFHYBIGZYKYJYEYDYGPPZOZJZYKYOYMYEYDJYGPOZJYOYDYEYGTYOYPUAUBYKYNUAUBYKFHYAR
    KZGZSKGZYLYSYKYSFYDSWCGZJZSWDGZPZYDYTUUBPZPZOZSKGZYKYRUUFSFYRHXRRKZGZHXTRKZGZOUUFXRXTRHUCUUIUUCU
    UKUUEUUIHXORKZGZHXQRKZGZPUUCXOXQRHUDUUMUUAUUOUUBUUMHXLRKZGZHXNRKZGZJUUAXLXNRHUEUUQYDUUSYTRHCUFZR
    SHDUGZUHUIRSHEUGZUJUIUUKUUQHXSRKZGZPUUEXLXSRHUDUUQYDUVDUUDUUTUVDUUSUUOPUUDXNXQRHUDUUSYTUUOUUBUVA
    UVBUJUIUJUIUKUIULUUGFUUCSKGZFUUESKGZOYKUUCUUESFUCUVEYHUVFYJUVEFUUASKGZFUUBSKGZPYHUUAUUBSFUDUVGYF
    UVHYGUVGFYDSKGZFYTSKGZJYFYDYTSFUEUVIYDUVJYEYDSFUMZSFWCUFZUHUISFWDUFZUJUIUVFUVIFUUDSKGZPYJYDUUDSF
    UDUVIYDUVNYIUVKUVNUVJUVHPYIYTUUBSFUDUVJYEUVHYGUVLUVMUJUIUJUIUKUIUIUNYLYSYARSHFUOUNUIUPUQYCHFYBIG
    ZHKURZFKZURZXKFHYBUSUVRSRXJIGZSKURZRKZURZXKUVRUTCGZSUTDIZGZJZSUTEIZGZPZUWCUWEUWHPZPZOZSKZURZUTKU
    RZUWBUVRUWCHUWDGZJZHUWGGZPZUWCUWPUWRPZPZOZHKURZUTKURUWOUVPUXCFUTUTUVQGUTUVOFKGZHKURUXCUVOFUTHVAU
    XDUXBHUXDUTHFYQGZSKGZFKGZUXBUVOUXFFUTYARSFHUOULUXGUTXIFKZGZUXBUXFXIFUTUXFHVQSVRGZJZSWRGZPZVQUXJU
    XLPZPZOZSKGZXIUXEUXPSHUXEFUUHGZFUUJGZOUXPXRXTRFUCUXRUXMUXSUXOUXRFUULGZFUUNGZPUXMXOXQRFUDUXTUXKUY
    AUXLUXTFUUPGZFUURGZJUXKXLXNRFUEUYBVQUYCUXJRFCUFZRSFDUGZUHUIRSFEUGZUJUIUXSUYBFUVCGZPUXOXLXSRFUDUY
    BVQUYGUXNUYDUYGUYCUYAPUXNXNXQRFUDUYCUXJUYAUXLUYEUYFUJUIUJUIUKUIULUXQHUXMSKGZHUXOSKGZOXIUXMUXOSHU
    CUYHXEUYIXAUYHHUXKSKGZHUXLSKGZPXEUXKUXLSHUDUYJVTUYKWSUYJHVQSKGZHUXJSKGZJVTVQUXJSHUEUYLVQUYMVSVQS
    HUMZSHVRUFZUHUISHWRUFZUJUIUYIUYLHUXNSKGZPXAVQUXNSHUDUYLVQUYQWTUYNUYQUYMUYKPWTUXJUXLSHUDUYMVSUYKW
    SUYOUYPUJUIUJUIUKUIUIULUXIUTXEFKZGZUTXAFKZGZOUXBXEXAFUTUCUYSUWSVUAUXAUYSUTVTFKZGZUTWSFKZGZPUWSVT
    WSFUTUDVUCUWQVUEUWRVUCUTVQFKZGZUTVSFKZGZJUWQVQVSFUTUEVUGUWCVUIUWPFUTCUFZFHUTDUGZUHUIZFHUTEUGZUJU
    IZVUAVUGUTWTFKZGZPUXAVQWTFUTUDVUGUWCVUPUWTVUJVUPVUIVUEPUWTVSWSFUTUDVUIUWPVUEUWRVUKVUMUJUIUJUIZUK
    UIUIUIVBUIVCUXCUWNUTUWNUXCUWLUXBSHHUWMGHUWISKGZHUWKSKGZOUXBUWIUWKSHUCVURUWSVUSUXAVURHUWFSKGZHUWH
    SKGZPUWSUWFUWHSHUDVUTUWQVVAUWRVUTHUWCSKGZHUWESKGZJUWQUWCUWESHUEVVBUWCVVCUWPUWCSHUMZSHUWDUFZUHUIS
    HUWGUFZUJUIVUSVVBHUWJSKGZPUXAUWCUWJSHUDVVBUWCVVGUWTVVDVVGVVCVVAPUWTUWEUWHSHUDVVCUWPVVAUWRVVEVVFU
    JUIUJUIUKUIVCUNVBUIUWBUWOUVTUWNRUTUTUWAGUTUVSRKGZSKURUWNUVSRUTSVAVVHUWLSVVHUTSRUXHGZHKGZRKGZUWLU
    VSVVJRUTXIFHRSUOULVVKUTYQGZUWLVVJYARUTVVJSXLHXMGZJZHXPGZPZXLVVMVVOPZPZOZHKGZYAVVIVVSHSVVIRUYRGZR
    UYTGZOVVSXEXAFRUCVWAVVPVWBVVRVWARVUBGZRVUDGZPVVPVTWSFRUDVWCVVNVWDVVOVWCRVUFGZRVUHGZJVVNVQVSFRUEV
    WEXLVWFVVMFRCUFZFHRDUGZUHUIFHREUGZUJUIVWBVWERVUOGZPVVRVQWTFRUDVWEXLVWJVVQVWGVWJVWFVWDPVVQVSWSFRU
    DVWFVVMVWDVVOVWHVWIUJUIUJUIUKUIULVVTSVVPHKGZSVVRHKGZOYAVVPVVRHSUCVWKXRVWLXTVWKSVVNHKGZSVVOHKGZPX
    RVVNVVOHSUDVWMXOVWNXQVWMSXLHKGZSVVMHKGZJXOXLVVMHSUEVWOXLVWPXNXLHSUMZHSXMUFZUHUIHSXPUFZUJUIVWLVWO
    SVVQHKGZPXTXLVVQHSUDVWOXLVWTXSVWQVWTVWPVWNPXSVVMVVOHSUDVWPXNVWNXQVWRVWSUJUIUJUIUKUIUIULVVLUTUUHG
    ZUTUUJGZOUWLXRXTRUTUCVXAUWIVXBUWKVXAUTUULGZUTUUNGZPUWIXOXQRUTUDVXCUWFVXDUWHVXCUTUUPGZUTUURGZJUWF
    XLXNRUTUEVXEUWCVXFUWERUTCUFZRSUTDUGZUHUIRSUTEUGZUJUIVXBVXEUTUVCGZPUWKXLXSRUTUDVXEUWCVXJUWJVXGVXJ
    VXFVXDPUWJXNXQRUTUDVXFUWEVXDUWHVXHVXIUJUIUJUIUKUIUIUIVBUIVCUNUIXKUWBRSXJUSUNUIUIUPXFXCVDZXHPXKXH
    PXFXCVEVXKXKXHXHVXKUTVFUTXFIGZVFUTXCIGZOZVFKLZQZXKUTVFXFXCVGVXPVHVIVXOIGZVHKURZVIKURZXKVIVHVXOUS
    VXSVHVIXJIGZVHKURZVIKURZXKVXRVYAVIVXQVXTVHVXQVHVIVXNUTKGZVFKGZVXTVXNUTVFVIVHUOVYDVICGZVHVIDIZGZJ
    ZVHVIEIZGZPZVYEVYGVYJPZPZOZVXTVYDVHVYEVFVYFGZJZVFVYIGZPZVYEVYOVYQPZPZOZVFKGZVYNVYCWUAVFVHVYCVIVX
    LUTKGZVIVXMUTKGZOWUAVXLVXMUTVIUCWUCVYRWUDVYTWUCVIVFUYSHKGZUTKGZVYRVXLWUEUTVIXEFHUTVFUOULWUFVIUWC
    VFUWDGZJZVFUWGGZPZUTKZGZVYRWUEWUJUTVIWUEVFUWSHKGZWUJUYSUWSHVFVUNULWUMVFUWQHKGZVFUWRHKGZPWUJUWQUW
    RHVFUDWUNWUHWUOWUIWUNVFUWCHKGZVFUWPHKGZJWUHUWCUWPHVFUEWUPUWCWUQWUGUWCHVFUMZHVFUWDUFZUHUIZHVFUWGU
    FZUJUIUIULWULVIWUHUTKZGZVIWUIUTKZGZPVYRWUHWUIUTVIUDWVCVYPWVEVYQWVCVIUWCUTKZGZVIWUGUTKZGZJVYPUWCW
    UGUTVIUEWVGVYEWVIVYOUTVICUFZUTVFVIDUGZUHUIZUTVFVIEUGZUJUIUIUIZWUDVIVFVUAHKZGZUTKGZVYTVXMWVPUTVIX
    AFHUTVFUOZULWVQVIUWCWUGWUIPZPZUTKGZVYTWVPWVTUTVIWVPVFUXAHKZGZWVTVUAUXAHVFVUQULWWCWUPVFUWTHKGZPWV
    TUWCUWTHVFUDWUPUWCWWDWVSWURWWDWUQWUOPWVSUWPUWRHVFUDWUQWUGWUOWUIWUSWVAUJUIUJUIZUIZULWWAWVGVIWVSUT
    KGZPVYTUWCWVSUTVIUDWVGVYEWWGVYSWVJWWGWVIWVEPVYSWUGWUIUTVIUDWVIVYOWVEVYQWVKWVMUJUIUJUIUIUIUKUIULW
    UBVHVYRVFKZGZVHVYTVFKGZOVYNVYRVYTVFVHUCWWIVYKWWJVYMWWIVHVYPVFKGZVHVYQVFKGZPVYKVYPVYQVFVHUDWWKVYH
    WWLVYJWWKVHVYEVFKGZVHVYOVFKGZJVYHVYEVYOVFVHUEWWMVYEWWNVYGVYEVFVHUMZVFVHVYFUFZUHUIVFVHVYIUFZUJUIZ
    WWJWWMVHVYSVFKGZPVYMVYEVYSVFVHUDWWMVYEWWSVYLWWOWWSWWNWWLPVYLVYOVYQVFVHUDWWNVYGWWLVYJWWPWWQUJUIUJ
    UIUKUIUIVYNVHVIUXHGZHKGZVXTWXAVYNWXAVHVYEHVYFGZJZHVYIGZPZVYEWXBWXDPZPZOZHKGZVYNWWTWXHHVHWWTVIUYR
    GZVIUYTGZOWXHXEXAFVIUCWXJWXEWXKWXGWXJVIVUBGZVIVUDGZPWXEVTWSFVIUDWXLWXCWXMWXDWXLVIVUFGZVIVUHGZJWX
    CVQVSFVIUEWXNVYEWXOWXBFVICUFZFHVIDUGZUHUIFHVIEUGZUJUIWXKWXNVIVUOGZPWXGVQWTFVIUDWXNVYEWXSWXFWXPWX
    SWXOWXMPWXFVSWSFVIUDWXOWXBWXMWXDWXQWXRUJUIUJUIUKUIULWXIVHWXEHKGZVHWXGHKGZOVYNWXEWXGHVHUCWXTVYKWY
    AVYMWXTVHWXCHKGZVHWXDHKGZPVYKWXCWXDHVHUDWYBVYHWYCVYJWYBVHVYEHKGZVHWXBHKGZJVYHVYEWXBHVHUEWYDVYEWY
    EVYGVYEHVHUMZHVHVYFUFZUHUIHVHVYIUFZUJUIWYAWYDVHWXFHKGZPVYMVYEWXFHVHUDWYDVYEWYIVYLWYFWYIWYEWYCPVY
    LWXBWXDHVHUDWYEVYGWYCVYJWYGWYHUJUIUJUIUKUIUIUNVXTWXAXIFHVIVHUOUNUIUIUIVBVBXKVYBVIVHXJUSUNUIUIUIX
    HVJUJUPUBXGWBXDXDXGVXLVFKURZUTKZURZWBUTVFXFUSWYLUTVFUTWAIGZWUIPZVFKLZQZWBWYLVHVIWYOIGZVHKURZVIKZ
    URZWYPWYLWWHURZVIKURWYTWYJXUAUTVIVIWYKGWUCVFKURXUAVXLUTVIVFVAWUCVYRVFWVNVBUIVCXUAWYRVIXUAVYKVHKU
    RWYRVYRVYKVFVHWWRVCVYKWYQVHVYKVHVIWYNUTKGZVFKGZWYQXUCVYKXUCWWIVYKXUBVYRVFVHXUBVIWYMUTKGZWVEPVYRW
    YMWUIUTVIUDXUDVYPWVEVYQXUDVIVFVUCHKGZUTKGZVYPWYMXUEUTVIVTFHUTVFUOULXUFWVCVYPXUEWUHUTVIXUEWUNWUHV
    UCUWQHVFVULULWUTUIULWVLUIUIWVMUJUIULWWRUIZUNWYQXUCWYNUTVFVIVHUOZUNUIVBUIVBUIWYPWYTVIVHWYOUSZUNUI
    WBWYPUTVFWAEVKZUNUIUIXDVJUKUPXBURZFKZURZYDWEPZHKZURZOXDWGOSXULXUOSCGZRHSDIZGZHSEIZGZPZHKZGZPZRKU
    RZXUQXVCURZPZOSXULGZSXUOGZOXUQRXVCVLXVFXVIXVHXVJXVFXUQXVBPZHKZURZXVIXVFXUQRXURGZRXUTGZPZPZRKURZX
    VMXVEXVQRXUQXUQXVDXVPXUQVJZXVDRXUSHKGZRXVAHKGZPXVPXUSXVAHRUDXVTXVNXWAXVOHRXURUFHRXUTUFUJUIZUJVBX
    VMXVRXVKXVQHRRXVLGRXUQHKGZXVDPXVQXUQXVBHRUDXWCXUQXVDXVPXUQHRUMXWBUJUIVCUNUIXVIXVMXVISUYTGZHKURXV
    MXAFSHVAXWDXVKHXWDSVUFGZSVUOGZPXVKVQWTFSUDXWEXUQXWFXVBFSCUFXWFSVUHGZSVUDGZPXVBVSWSFSUDXWGXUSXWHX
    VAFHSDUGFHSEUGUJUIUJUIVBUIUNUIXVHXUQUTXURGZUTXUTGZPZUTKZURZPZXVJXUQXUQXVGXWMXVSXWMXVGXWKXVBUTHHX
    WLGHXWIUTKGZHXWJUTKGZPXVBXWIXWJUTHUDXWOXUSXWPXVAUTHXURUFUTHXUTUFUJUIVCUNUJXVJXWNXVJSYDHKZGZSWFGZ
    PXWNYDWEHSUDXWRXUQXWSXWMHSCUFXWSSUTWCGZUTWDGZPZUTKZURZHKZGZXWMWEXXDHSUTWCWDVMZULXXFSXXBHKGZUTKUR
    XWMXXBHSUTVAXXHXWKUTXXHSXWTHKGZSXXAHKGZPXWKXWTXXAHSUDXXIXWIXXJXWJHUTSDUGHUTSEUGUJUIVBUIUIUJUIUNU
    IUKUPVNXUMXDXUPWGXUMVXMVFKURZUTKURZXDXUMWWBURZUTKURXXLXUKXXMFUTUTXULGWVOURXXMXAFUTHVAVUAUXAHVUQV
    BUIVCXXMXXKUTXXMWVTVFKURXXKUXAWVTHVFWWEVCWVTVXMVFWVTWVPVXMWVPWVTWWFUNVXMWVPWVRUNUIVBUIVBUIXDXXLU
    TVFXCUSUNUIXUPUWCUTWFGZPZUTKURZWGXUPUWCWVSVFKURZPZUTKURXXPXUNXXRHUTUTXUOGUTXWQGZXXNPXXRYDWEHUTUD
    XXSUWCXXNXXQHUTCUFXXNUTXXEGZXXQWEXXDHUTXXGULXXTUTVFWCGZVFWDGZPZVFKURZHKGZXXQXXDXYDHUTXXBXYCUTVFV
    FXXCGVFXWTUTKGZVFXXAUTKGZPXYCXWTXXAUTVFUDXYFXYAXYGXYBUTVFWCUFUTVFWDUFUJUIVCULXYEUTXYCHKGZVFKURXX
    QXYCHUTVFVAXYHWVSVFXYHUTXYAHKGZUTXYBHKGZPWVSXYAXYBHUTUDXYIWUGXYJWUIHVFUTDUGHVFUTEUGUJUIVBUIUIUIZ
    UJUIVCXXRXXOUTUWCUWCXXQXXNUWCVJZXXNXXQXYKUNUJVBUIWGXXPUTCWFVMZUNUIUKUPVOWBWMWGWQWBWYPWMXUJWYPWYT
    WMXUIWYTVIVHVIWLIGZVYJPZVHKLZQZWMWYTVFUTXYPIGZVFKURZUTKZURZXYQWYTVPCGZVFVPDIZGZJZVFVPEIZGZPZVFKZ
    URZVPKURZYUAWYTYUBVHYUCGZJZVHYUFGZPZVHKURZVPKURYUKWYRYUPVIVPVPWYSGVPWYQVIKGZVHKURYUPWYQVIVPVHVAY
    UQYUOVHYUQVPXUCVIKGZYUOWYQXUCVIVPXUHULYURVPVYKVIKGZYUOXUCVYKVIVPXUGULYUSVPVYHVIKZGZVPVYJVIKZGZPY
    UOVYHVYJVIVPUDYVAYUMYVCYUNYVAVPVYEVIKZGZVPVYGVIKZGZJYUMVYEVYGVIVPUEYVEYUBYVGYULVIVPCUFVIVHVPDUGU
    HUIVIVHVPEUGUJUIUIUIVBUIVCYUPYUJVPYUJYUPYUHYUOVFVHVHYUIGVHYUEVFKGZVHYUGVFKGZPYUOYUEYUGVFVHUDYVHY
    UMYVIYUNYVHVHYUBVFKGZVHYUDVFKGZJYUMYUBYUDVFVHUEYVJYUBYVKYULYUBVFVHUMVFVHYUCUFUHUIVFVHYUFUFUJUIVC
    UNVBUIYUAYUKXYSYUJUTVPVPXYTGVPXYRUTKGZVFKURYUJXYRUTVPVFVAYVLYUHVFYVLVPVFUTXYOVIKGZVHKGZUTKGZYUHX
    YRYVNUTVPXYOVIVHUTVFUOULYVOVPWUKGZYUHYVNWUJUTVPYVNVFUWCVHUWDGZJZVHUWGGZPZVHKGZWUJYVMYVTVHVFYVMUT
    XYNVIKGZUTYVBGZPYVTXYNVYJVIUTUDYWBYVRYWCYVSYWBUTVHVIWKAKGZBKGZVIKGZYVRXYNYWEVIUTWKABVIVHUOULYWFU
    TYUTGZYVRYWEVYHVIUTYWEVHVYEBVYFGZJZBKGZVYHYWDYWIBVHYWDVIWHAKGZVIWJAKGZJYWIWHWJAVIUEYWKVYEYWLYWHA
    VICUFABVIDUGUHUIULYWJVHVYEBKGZVHYWHBKGZJVYHVYEYWHBVHUEYWMVYEYWNVYGVYEBVHUMBVHVYFUFUHUIUIULYWGUTY
    VDGZUTYVFGZJYVRVYEVYGVIUTUEYWOUWCYWPYVQVIUTCUFVIVHUTDUGUHUIUIUIVIVHUTEUGUJUIULYWAVFYVRVHKGZVFYVS
    VHKGZPWUJYVRYVSVHVFUDYWQWUHYWRWUIYWQVFUWCVHKGZVFYVQVHKGZJWUHUWCYVQVHVFUEYWSUWCYWTWUGUWCVHVFUMVHV
    FUWDUFUHUIVHVFUWGUFUJUIUIULYVPVPWVBGZVPWVDGZPYUHWUHWUIUTVPUDYXAYUEYXBYUGYXAVPWVFGZVPWVHGZJYUEUWC
    WUGUTVPUEYXCYUBYXDYUDUTVPCUFUTVFVPDUGUHUIUTVFVPEUGUJUIUIUIVBUIVCUNUIXYQYUAUTVFXYPUSUNUIWMXYQVIVH
    WLEVKUNUIUIUIWGXXPWQXYMXXPUWCUTWPGZPZUTKURZWQXXOYXFUTUWCUWCXXNYXEXYLXXNXXQYXEXYKYXEXXQYXEUTUTWIG
    ZUTWNGZPZUTKZURZAKGZXXQWOYXLAUTUTWIWNVMULYXMUTVFWIGZVFWNGZPZVFKURZAKGZXXQYXLYXQAUTYXJYXPUTVFVFYX
    KGVFYXHUTKGZVFYXIUTKGZPYXPYXHYXIUTVFUDYXSYXNYXTYXOUTVFWIUFUTVFWNUFUJUIVCULYXRUTYXPAKGZVFKURXXQYX
    PAUTVFVAYYAWVSVFYYAUTYXNAKGZUTYXOAKGZPWVSYXNYXOAUTUDYYBWUGYYCWUIAVFUTDUGAVFUTEUGUJUIVBUIUIUIUNUI
    UJVBWQYXGUTCWPVMUNUIUIUKUP $.
$}

$( q11_63: PM *11.63, Vol. I (1910) p. 166; Lean PM.q11_63 at ind, ind. $)
${
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i ps2 $.
  $d i t $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j ps2 $.
  $d j t $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k ps2 $.
  $d k t $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_63 $p |- ( -. ( ex2 ph2 ) -> ( fimp2 ph2 ps2 ) ) $=
    ( wex2 wn v.x v.y tap2 wap tlam tlam2 wall2 wfimp2 q11_25 qiffMp wi v.v v.u t2_21 bt-imp0
    cv-bneg0 cv-bap2a cv-neg cv-trans cv-imp cv-red0 cv-bap0 cv-sym cv-bl2 cv-mp q11_11 q11_32
    v.t v.i df-fimp2 v.k v.j wall df-all2 cv-all0 cv-refl ax-mp cv-ball00 cv-cbv0 qsyl )
    ACDZEFEAGZHZDZFIJZKZABLZVEVJEFAMNVJEVGFEBGZHZOZFIJZKZOZVJVKOEVHVNOZFIJZKZVQPQVSQPAGZHZDZWBQPBGZH
    ZOZOZQPVSGHZWBWERWGQPVREIZHZFIHZWHWKWGWKQFWAHZDZWLFWDHZOZOZFIHZWGWJWPFQWJPVHEIZHZPVNEIZHZOWPVHVN
    EPSWSWMXAWOWSPVGEIZHZDWMVGEPTXCWLEFPAUAZUBUCXAXCPVMEIZHZOWOVGVMEPSXCWLXFWNXDEFPBUAUDUCUDUCUEWQQW
    MFIHZQWOFIHZOWGWMWOFQSXGWCXHWFXGQWLFIHZDWCWLFQTXIWBFQWAUFZUBUCXHXIQWNFIHZOWFWLWNFQSXIWBXKWEXJFQW
    DUFUDUCUDUCUCUGWHWKVREFPQUHUGUCUIUJVIVOLZVQOVTVQOVIVOUKXLVTVQVQXLULUMULVIGHZUMULVOGHZOZUMIJZKZVT
    ULUMVIVOUNXQUOUPXPGHZUOIUQZUPIUQZVTUPUOXPURXTUOUPVSGHZUOIUQZUPIUQZVTXSYBUPXRYAUOXRUOUPXOULIHZUMI
    HZYAXOULUMUPUOUHYEUOUPAGZHZDZYGUOUPBGZHZOZOZYAYEUOUMYFHZDZYMUMYIHZOZOZUMIHZYLYDYQUMUOYDUPXMULIHZ
    UPXNULIHZOYQXMXNULUPSYSYNYTYPYSUPUMULWRHZFIHZULIHZYNXMUUBULUPVHEFULUMUHUEUUCUPUMULAGZHZDZULIHZYN
    UUBUUFULUPUUBUMFUUDHZDZFIHZUUFUUAUUIFUMUUAULXBHZDUUIVGEULTUUKUUHEFULAUAZUBUCUEUUJUMUUHFIHZDUUFUU
    HFUMTUUMUUEFUMUUDUFZUBUCUCUEUUGUPUUEULIZHZDYNUUEULUPTUUPYMULUMUPAUAZUBUCUCUCYTUPUMULWTHZFIHZULIH
    ZYPXNUUSULUPVNEFULUMUHUEUUTUPUUEUMULBGZHZOZULIZHZYPUUSUVCULUPUUSUMUUHFUVAHZOZFIHZUVCUURUVGFUMUUR
    UUKULXEHZOUVGVGVMEULSUUKUUHUVIUVFUULEFULBUAUDUCUEUVHUUMUMUVFFIHZOUVCUUHUVFFUMSUUMUUEUVJUVBUUNFUM
    UVAUFUDUCUCUEUVEUUPUPUVBULIZHZOYPUUEUVBULUPSUUPYMUVLYOUUQULUMUPBUAUDUCUCUCZUDUCUEYRUOYNUMIHZUOYP
    UMIZHZOYLYNYPUMUOSUVNYHUVPYKUVNUOYMUMIHZDYHYMUMUOTUVQYGUMUOYFUFZUBUCUVPUVQUOYOUMIHZOYKYMYOUMUOSU
    VQYGUVSYJUVRUMUOYIUFUDUCUDUCUCYLUOUPWIHZFIHZYAUWAYLUWAUOFYFHZDZUWBFYIHZOZOZFIHZYLUVTUWFFUOUVTUPW
    RHZUPWTHZOUWFVHVNEUPSUWHUWCUWIUWEUWHUPXBHZDUWCVGEUPTUWJUWBEFUPAUAZUBUCUWIUWJUPXEHZOUWEVGVMEUPSUW
    JUWBUWLUWDUWKEFUPBUAUDUCZUDUCUEUWGUOUWCFIHZUOUWEFIZHZOYLUWCUWEFUOSUWNYHUWPYKUWNUOUWBFIZHZDYHUWBF
    UOTUWRYGFUOYFUFZUBUCUWPUWRUOUWDFIZHZOYKUWBUWDFUOSUWRYGUXAYJUWSFUOYIUFUDUCUDUCUCUGYAUWAVREFUPUOUH
    UGUCUCUCUSUSVTYCUPUOVSURUGUCUCUCVQUTUDUIVAVJVJVPVKVJUTVPXNUMIUQZULIZUQZVKULUMVOURUXDULUVCUMIJZKZ
    VKUXDFEUXEGHZFIUQZEIZUQZUXFUXDUWOUQZUPIUQZUXJUXDUVOUQZUPIUQUXLUXBUXMULUPUPUXCHYTUMIUQUXMXNULUPUM
    VBYTYPUMUVMUSUCVCUXMUXKUPUXKUXMUWEYPFUMUMUWOHUMUWQHZUMUWTHZOYPUWBUWDFUMSUXNYMUXOYOFUMYFUFFUMYIUF
    UDUCVCUGUSUCUXJUXLUXHUXKEUPUPUXIHUPUXGEIHZFIUQUXKUXGEUPFVBUXPUWEFUXPUPFEUVDHZUMIHZEIHZUWEUXGUXRE
    UPUVCULUMEFUHUEUXSUWIUWEUXRVNEUPUXRFUMVFHZUMVLHZOZUMIHZVNUXQUYBUMFUXQEUUOHZEUVKHZOUYBUUEUVBULESU
    YDUXTUYEUYAULUMEAUAULUMEBUAUDUCUEUYCFUXTUMIHZFUYAUMIHZOVNUXTUYAUMFSUYFVGUYGVMUMFVFUFUMFVLUFUDUCU
    CUEUWMUCUCUSUCVCUGUCUXFUXJEFUXEURUGUCVKUXFULUMABUNUGUCUCUDUIVD $.
$}

$( q11_7: PM *11.7, Vol. I (1910) p. 166; Lean PM.q11_7 at ind. $)
${
  $d i j $.
  $d i k $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k ph2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q11_7 $p |- ( ( ex2 ( \ x . ( \ y . ( ( ( ph2 x ) y ) \/ ( ( ph2 y ) x ) ) ) ) ) <-> ( ex2 ph2 ) ) $=
    ( tap2 wap wo tlam tlam2 wex2 v.u v.v wb q11_41 cv-refl v.i v.t wex df-ex2 v.j wn wall
    df-ex v.k cv-bneg0 cv-red0 cv-bl2 cv-bap0 cv-bap2a cv-trans cv-neg cv-cbv0 cv-ball00
    cv-all0 cv-sym cv-or cv-bor0 cv-iff cv-mp qiffSymm wa t4_2 q11_23 qandI t4_39 ax-mp t4_25
    qiffTrans )
    ABACDEZABCDZEZFZBGHZIZCIZAVJBGZHZIZFZVNVRVMVNJJKCDZEZKGHZIZFZAVHBAWADEZFZBGHZIZLVRVMLABCWAMWCVRW
    GVMVNVNWBVQVNNZWBOPWADEZOGZQZPGZQZVQPOWARWMSWLEZTZSGZUAZTZVQSWLUBWRPSVPDEZPGZQZSGZQZVQWROXBEZTZO
    GZUAZTZXCWQXGWQUCVSEZTZKGUAZTZTZUCGUAZXGWOXMSUCUCWPEUCWNSGEZTXMWNSUCUDXOXLXOUCSUCCDZEZTZUCGZUAZT
    ZSGEZXLWNYASUCWNSSWJEZTZSGZUAZTZPGEZYAWKYGPSSWJUBUEYHSYFPGEZTYAYFPSUDYIXTYISPXPEZTZUCGUAZPGEZXTY
    FYLPSYDYKSUCUCYEEUCYCSGEZTYKYCSUCUDYNYJYNUCPSCDZEZSGEZYJYCYPSUCYCSOPVTJGZEZKGEZOGEZYPWIYTOSVTJKP
    OUFUEUUASPOCDZEZOGEZYPYTUUCOSYTOPVSEZKGEUUCYSUUEKOJPVSUGZUEKPOCUHUIUEOPSCUHZUIUIUESPUCCUHZUIUJUI
    UKUEYMSYKPGEZUCGUAXTYKPSUCULUUIXRUCUUISYJPGEZTXRYJPSUDUUJXQPSXPUGZUJUIUMUIUIUJUIUIUEYBUCXTSGEZTX
    LXTSUCUDUULXKUULUCSVSEZTZKGUAZSGEZXKXTUUOSUCXRUUNUCKKXSEKXQUCGEZTUUNXQUCKUDUUQUUMUCSKCUHZUJUIUKU
    EUUPUCUUNSGEZKGUAXKUUNSUCKULUUSXJKUUSUCUUMSGZEZTXJUUMSUCUDUVAXISUCVSUGZUJUIUMUIUIUJUIUIUJUIUKXGX
    NXEXMOUCUCXFEUCXDOGEZTXMXDOUCUDUVCXLUVCUCOVSEZTZKGZUAZTZOGEZXLXDUVHOUCXDOKWTEZTZKGUAZTZSGEZUVHXA
    UVMSOKWTUBUEUVNOUVLSGEZTUVHUVLSOUDUVOUVGUVOOUVKSGEZKGUAUVGUVKSOKULUVPUVEKUVPOUVJSGEZTUVEUVJSOUDU
    VQUVDUVQOUUTEZUVDUVJUUMSOUVJKPSVJAGZEZBGEZPGEZUUMWSUWAPKVJABSPUFUEUWBKSPCDZEZPGEZUUMUWAUWDPKUWAP
    SVIEZBGEZUWDUVTUWFBPASVIUGZUEBSPCUHZUIUEPSKCUHZUIUIUESOVSUGZUIUJUIUMUIUJUIUIUEUVIUCUVGOGEZTXLUVG
    OUCUDUWLXKUWLUCUVEOGZEZKGUAXKUVEOUCKULUWNXJKUWNUCUVDOGEZTXJUVDOUCUDUWOXIOUCVSUGZUJUIUMUIUJUIUIUJ
    UIUKUNUIUJXCXHOXBUBUNUIVQXCSPVPRUNUIUIUIZUOWGOPWFDEZOGZQZPGZQZVMPOWFRUXBSUXAEZTZSGZUAZTZVMSUXAUB
    UXGPSVLDEZPGZQZSGZQZVMUXGOUXKEZTZOGZUAZTZUXLUXFUXPUXFKXPEZXIFZTZKGUAZTZTZUCGUAZUXPUXDUYCSUCUCUXE
    EUCUXCSGEZTUYCUXCSUCUDUYEUYBUYEUCUCYOEZXQFZTZUCGZUAZTZSGEZUYBUXCUYKSUCUXCSSUWSEZTZSGZUAZTZPGEZUY
    KUWTUYQPSSUWSUBUEUYRSUYPPGEZTUYKUYPPSUDUYSUYJUYSSUCUWCEZYJFZTZUCGUAZPGEZUYJUYPVUCPSUYNVUBSUCUCUY
    OEUCUYMSGEZTVUBUYMSUCUDVUEVUAVUEUCUWDYPFZSGEZVUAUYMVUFSUCUYMSOPWEAGEZBGEZOGEZVUFUWRVUIOSWEABPOUF
    UEVUJSOUWCEZUUCFZOGEZVUFVUIVULOSVUIOBUWCEZPVIEZFZBGEZVULVUHVUPBOVUHPVHAGZEZPWDAGZEZFVUPVHWDAPUPV
    USVUNVVAVUOABPCUHVVAPBAYREZKGEZAGEZVUOWDVVCAPVTJKABUFZUEVVDPUVSEVUOVVCVJAPVVCBAVSEZKGEVJVVBVVFKB
    JAVSUGUEKABCUHUIZUEAPVIUGUIUIUOUIUEVUQOVUNBGEZOVUOBGEZFVULVUNVUOBOUPVVHVUKVVIUUCBOUWCUGBPOCUHUOU
    IUIUEVUMSVUKOGZEZUUDFVUFVUKUUCOSUPVVKUWDUUDYPOSUWCUGZUUGUOUIUIUIUEVUGUCUWDSGEZYQFVUAUWDYPSUCUPVV
    MUYTYQYJSUCUWCUGZUUHUOUIUIUJUIUKUEVUDSVUBPGEZUCGUAUYJVUBPSUCULVVOUYHUCVVOSVUAPGEZTUYHVUAPSUDVVPU
    YGVVPSUYTPGEZUUJFUYGUYTYJPSUPVVQUYFUUJXQPUCSCUHZUUKUOUIUJUIUMUIUIUJUIUIUEUYLUCUYJSGEZTUYBUYJSUCU
    DVVSUYAVVSUCKYOEZUUMFZTZKGUAZSGEZUYAUYJVWCSUCUYHVWBUCKKUYIEKUYGUCGEZTVWBUYGUCKUDVWEVWAVWEKUYFUCG
    EZUUQFVWAUYFXQUCKUPVWFVVTUUQUUMUCKYOUGZUURUOUIUJUIUKUEVWDUCVWBSGEZKGUAUYAVWBSUCKULVWHUXTKVWHUCVW
    ASGZEZTUXTVWASUCUDVWJUXSVWJUCVVTSGZEZUVAFUXSVVTUUMSUCUPVWLUXRUVAXISKUCCUHZUVBUOUIUJUIUMUIUIUJUIU
    IUJUIUKUXPUYDUXNUYCOUCUCUXOEUCUXMOGEZTUYCUXMOUCUDVWNUYBVWNUCKUUBEZUVDFZTZKGUAZTZOGEZUYBUXMVWSOUC
    UXMOKUXIEZTZKGUAZTZSGEZVWSUXJVXDSOKUXIUBUEVXEOVXCSGEZTVWSVXCSOUDVXFVWRVXFOVXBSGEZKGUAVWRVXBSOKUL
    VXGVWQKVXGOVXASGEZTVWQVXASOUDVXHVWPVXHOVWIEZVWPVXAVWASOVXAKPSVKAGEZBGEZPGEZVWAUXHVXKPKVKABSPUFUE
    VXLKYPUWDFZPGEZVWAVXKVXMPKVXKPBYOEZUWFFZBGEZVXMVXJVXPBPVXJSVUREZUVTFVXPVHVJASUPVXRVXOUVTUWFABSCU
    HUWHUOUIUEVXQPVXOBGEZUWGFVXMVXOUWFBPUPVXSYPUWGUWDBPYOUGUWIUOUIUIUEVXNKYPPGEZUWEFVWAYPUWDPKUPVXTV
    VTUWEUUMPKYOUGZUWJUOUIUIUIUEVXIOVWKEZUVRFVWPVVTUUMSOUPVYBVWOUVRUVDSKOCUHZUWKUOUIUIUJUIUMUIUJUIUI
    UEVWTUCVWROGEZTUYBVWROUCUDVYDUYAVYDUCVWQOGEZKGUAUYAVWQOUCKULVYEUXTKVYEUCVWPOGEZTUXTVWPOUCUDVYFUX
    SVYFUCVWOOGEZUWOFUXSVWOUVDOUCUPVYGUXRUWOXIOKUCCUHZUWPUOUIUJUIUMUIUJUIUIUJUIUKUNUIUJUXLUXQOUXKUBU
    NUIVMUXLSPVLRUNUIUIUIUQURUSVRVNBUVSHZIZFZVNVNVNLZVQVYJLZUTVRVYKLVYLVYMVNVAWBBVUTHZIZLVYMABWAVBWB
    VQVYOVYJUWQVYOOPVYNDEZOGZQZPGZQZVYJPOVYNRVYTSVYSEZTZSGZUAZTZVYJSVYSUBWUEPSVYIDEZPGZQZSGZQZVYJWUE
    OWUIEZTZOGZUAZTZWUJWUDWUNWUDUXRTZKGUAZTZTZUCGUAZWUNWUBWUSSUCUCWUCEUCWUASGEZTWUSWUASUCUDWVAWURWVA
    UCUYFTZUCGZUAZTZSGEZWURWUAWVESUCWUASSVYQEZTZSGZUAZTZPGEZWVEVYRWVKPSSVYQUBUEWVLSWVJPGEZTWVEWVJPSU
    DWVMWVDWVMSUYTTZUCGUAZPGEZWVDWVJWVOPSWVHWVNSUCUCWVIEUCWVGSGEZTWVNWVGSUCUDWVQUYTWVQVVMUYTWVGUWDSU
    CWVGSOPWDBGEZAGEZOGEZUWDVYPWVSOSWDBAPOUFUEWVTVVKUWDWVSVUKOSWVSOAUWCEZAGZEVUKWVRWWAAOWVRPVVCBGEZW
    WAWDVVCBPVVEUEWWCPVOEZWWAVVCVJBPVVGUEBAPCUHZUIUIUEAOUWCUGUIUEVVLUIUIUEVVNUIUJUIUKUEWVPSWVNPGEZUC
    GUAWVDWVNPSUCULWWFWVBUCWWFVVQTWVBUYTPSUDVVQUYFVVRUJUIUMUIUIUJUIUIUEWVFUCWVDSGEZTWURWVDSUCUDWWGWU
    QWWGUCVVTTZKGUAZSGEZWUQWVDWWISUCWVBWWHUCKKWVCEVWFTWWHUYFUCKUDVWFVVTVWGUJUIUKUEWWJUCWWHSGEZKGUAWU
    QWWHSUCKULWWKWUPKWWKVWLTWUPVVTSUCUDVWLUXRVWMUJUIUMUIUIUJUIUIUJUIUKWUNWUTWULWUSOUCUCWUMEUCWUKOGEZ
    TWUSWUKOUCUDWWLWURWWLUCVWOTZKGUAZTZOGEZWURWUKWWOOUCWUKOKWUGEZTZKGUAZTZSGEZWWOWUHWWTSOKWUGUBUEWXA
    OWWSSGEZTWWOWWSSOUDWXBWWNWXBOWWRSGEZKGUAWWNWWRSOKULWXCWWMKWXCOWWQSGEZTWWMWWQSOUDWXDVWOWXDVYBVWOW
    WQVVTSOWWQKPSVOEZAGEZPGEZVVTWUFWXFPKVJBASPUFUEWXGVXTVVTWXFYPPKWXFPAYOEZAGEYPWXEWXHAPBASCUHUEAPYO
    UGUIUEVYAUIUIUEVYCUIUJUIUMUIUJUIUIUEWWPUCWWNOGEZTWURWWNOUCUDWXIWUQWXIUCWWMOGEZKGUAWUQWWMOUCKULWX
    JWUPKWXJVYGTWUPVWOOUCUDVYGUXRVYHUJUIUMUIUJUIUIUJUIUKUNUIUJWUJWUOOWUIUBUNUIVYJWUJSPVYIRUNUIUIUIUQ
    URVCVNVQVNVYJVDVEVNVYKVNVNVNFZLVNVYKLVNVFVNVNWXKVYKWHVNVNVNVYJWHVNYRQZKGZQZVYJKJCRWXNPWXMEZTZPGZ
    UAZTZVYJPWXMUBWXSKPVYIDEZKGZQZPGZQZVYJWXSJWYCEZTZJGZUAZTZWYDWXRWYHWXRWWOTZOGUAZWYHWXPWYJPOOWXQEO
    WXOPGEZTWYJWXOPOUDWYLWWOWYLOVUKTZOGZUAZTZPGEZWWOWXOWYPPOWXOPYSTZPGZUAZTZKGEZWYPWXLXUAKPPYRUBUEXU
    BPWYTKGEZTWYPWYTKPUDXUCWYOXUCPUWMUAZKGEZWYOWYTXUDKPWYRUVEPOOWYSEOYSPGEZTUVEYSPOUDXUFUVDXUFOUUEPG
    EUVDYSUUEPOUUFUEPOVSUGUIUJUIUKUEXUEPUVFEZOGUAWYOUVEKPOULXUGWYMOXUGPUVDKGEZTWYMUVDKPUDXUHVUKKOPCU
    HUJUIUMUIUIUJUIUIUEWYQOWYOPGZEZTWWOWYOPOUDXUJWWNXUJOKUWCEZTZKGUAZPGEZWWNWYOXUMPOWYMXULOKKWYNEKVV
    JEZTXULVUKOKUDXUOXUKOKUWCUGUJUIUKUEXUNOXULPGEZKGUAWWNXULPOKULXUPWWMKXUPOXUKPGEZTWWMXUKPOUDXUQVWO
    PKOCUHUJUIUMUIUIUJUIUIUJUIUKWYHWYKWYFWYJJOOWYGEOWYEJGEZTWYJWYEJOUDXURWWOXUROOJCDZEZTZOGZUAZTZJGE
    ZWWOWYEXVDJOWYEJJWYAEZTZJGZUAZTZPGEZXVDWYBXVJPJJWYAUBUEXVKJXVIPGEZTXVDXVIPJUDXVLXVCXVLJXUIEZXVCX
    VIWYOPJXVGWYMJOOXVHEOXVFJGEZTWYMXVFJOUDXVNVUKXVNOJUWCEZJGEVUKXVFXVOJOXVFJKWWDAGEZKGEZXVOWXTXVPKJ
    VJBAPKUFUEXVQJXUKKGEXVOXVPXUKKJXVPKWWBEXUKWWDWWAAKWWEUEAKUWCUGUIUEKJUWCUGUIUIUEJOUWCUGUIUJUIUKUE
    XVMJWYMPGEZOGUAXVCWYMPJOULXVRXVAOXVRJVUKPGEZTXVAVUKPJUDXVSXUTPOJCUHUJUIUMUIUIUJUIUIUEXVEOXVCJGEZ
    TWWOXVCJOUDXVTWWNXVTOKXUSEZTZKGUAZJGEZWWNXVCXWCJOXVAXWBOKKXVBEKXUTOGEZTXWBXUTOKUDXWEXWAOKXUSUGUJ
    UIUKUEXWDOXWBJGEZKGUAWWNXWBJOKULXWFWWMKXWFOXWAJGEZTWWMXWAJOUDXWGVWOJKOCUHUJUIUMUIUIUJUIUIUJUIUKU
    NUIUJWYDWYIJWYCUBUNUIVYJWYDPKVYIRUNUIUIUIUOUQURUSVGVG $.
$}

$( q11_71: PM *11.71, Vol. I (1910) p. 166; Lean PM.q11_71 at ind, ind. $)
${
  $d ch i $.
  $d ch j $.
  $d ch k $.
  $d ch m $.
  $d ch n $.
  $d ch t $.
  $d ch u $.
  $d ch v $.
  $d ch w $.
  $d ch x $.
  $d ch y $.
  $d ch z $.
  $d i j $.
  $d i ph $.
  $d i ps $.
  $d i th $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j ph $.
  $d j ps $.
  $d j t $.
  $d j th $.
  $d j v $.
  $d j w $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k m $.
  $d k n $.
  $d k ph $.
  $d k ps $.
  $d k th $.
  $d k v $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m th $.
  $d m w $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps $.
  $d n th $.
  $d n w $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph w $.
  $d ph x $.
  $d ph y $.
  $d ph z $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps w $.
  $d ps x $.
  $d ps y $.
  $d ps z $.
  $d t th $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d th u $.
  $d th v $.
  $d th w $.
  $d th x $.
  $d th y $.
  $d th z $.
  $d u v $.
  $d u w $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q11_71 $p |- ( ( ( ex ph ) /\ ( ex ch ) ) -> ( ( ( fimp ph ps ) /\ ( fimp ch th ) ) <-> ( fimp2 ( \ z . ( \ w . ( ( ph z ) /\ ( ch w ) ) ) ) ( \ z . ( \ w . ( ( ps z ) /\ ( th w ) ) ) ) ) ) ) $=
    ( wex wa wfimp wap tlam tlam2 wfimp2 wi wb wall2 v.v v.u tap2 v.x wall q10_1 cv-refl
    bt-imp0 cv-bap0 cv-imp cv-trans cv-mp qandI t3_47 df-fimp cv-and ax-mp qsyl cv-bvac0
    bt-and0 cv-red0 cv-sym cv-bl2 q11_11 v.y q11_3 df-all2 v.k v.j cv-ball00 cv-all0 cv-cbv0
    df-fimp2 cv-iff qiffMpr t2_02 v.t q11_2 qiffMp q10_28 qex_and_perm wn df-ex cv-neg
    qimpCongr t3_27 t2_05 t3_3 t2_04 v.m v.n q10_11_21 q10_21 v.i q10_35 t3_26 t3_22 t3_43
    qcomp wo df-and df-iff )
    CGZEGZHZCDIZEFIZHZAACJZBEJZHZBKLZAADJZBFJZHZBKLZMZNZXMXDNZHZNXAXDXMOZNXAXNXOXNXAXNNAXDXGXKNZNZBK
    LZPZXNQRXTXDQCJZREJZHZQDJZRFJZHZNZNZRQXTSJZXDYBYENZYCYFNZHZYHTCJZTDJZNZTKZUAZYKNZTEJZTFJZNZTKZUA
    ZYLNZHZXDYMNZYSUUEYRQYQJZNYSQYQUBYRYRUUHYKYRUCUUHQYNTKZJZQYOTKZJZNYKYNYOTQUDUUJYBUULYETQCUETQDUE
    UFUGUFUHUUDRUUCJZNUUERUUCUBUUDUUDUUMYLUUDUCUUMRYTTKZJZRUUATKZJZNYLYTUUATRUDUUOYCUUQYFTREUETRFUEU
    FUGUFUHUIXBYKNZXCYLNZHZUUGNUUFUUGNXBXCYKYLUJUUTUUFUUGUUGUURYSUUSUUEXBYRYKYKTCDUKZYKUCUFXCUUDYLYL
    TEFUKZYLUCUFULUUGUCUFUHUMYBYCYEYFUJUNYIRQXSAKZJZBKJZYJUVEYIUVERXDYBXFHZYEXJHZNZNZBKJZYIUVDUVIBRU
    VDQXDAKZJZQXRAKZJZNUVIXDXRAQUDUVLXDUVNUVHXDAQUOUVNQXGAKZJZQXKAKZJZNUVHXGXKAQUDUVPUVFUVRUVGUVPQXE
    AKZJZQXFAKZJZHUVFXEXFAQUPUVTYBUWBXFAQCUEXFAQUOULUGUVRQXIAKZJZQXJAKZJZHUVGXIXJAQUPUWDYEUWFXJAQDUE
    XJAQUOULUGUFUGUFUGUQUVJRXDBKZJZRUVHBKJZNYIXDUVHBRUDUWHXDUWIYHXDBRUOUWIRUVFBKJZRUVGBKJZNYHUVFUVGB
    RUDUWJYDUWKYGUWJRYBBKJZRXFBKZJZHYDYBXFBRUPUWLYBUWNYCYBBRUOBREUEULUGUWKRYEBKJZRXJBKZJZHYGYEXJBRUP
    UWOYEUWQYFYEBRUOBRFUEULUGUFUGUFUGUGURYJUVEXSABQRUSURUGUHUTXNYAXDAXRBKLZPZNZTXDVATUWRSJZNZVAKLZPZ
    OXNYAOXDTVAUWRVBUWTXNUXDYAXDXDUWSXMXDUCUWSUXAVAKUAZTKZUAZXMTVAUWRVCUXGTVATXHSJZVATXLSJZNZVAKLZPZ
    XMUXGVDVEUXKSJZVDKUAZVEKUAZUXLUXGVECJZVAEJZHZVEDJZVAFJZHZNZVAKZUAZVEKUAZUXOUXEUYDTVEVEUXFJVEUXAT
    KJZVAKUAUYDUXATVEVAVFUYFUYBVAUYFVEVATUVMJZBKJZTKJZUYBUXAUYHTVEXRABTVAUSUQUYIVEYNUXQHZYOUXTHZNZTK
    JZUYBUYHUYLTVEUYHVAYNXFHZYOXJHZNZBKZJZUYLUYGUYPBVAUYGTUVOJZTUVQJZNUYPXGXKATUDUYSUYNUYTUYOUYSTUVS
    JZTUWAJZHUYNXEXFATUPVUAYNVUBXFATCUEZXFATUOULUGZUYTTUWCJZTUWEJZHUYOXIXJATUPVUEYOVUFXJATDUEZXJATUO
    ULUGZUFUGUQUYRVAUYNBKZJZVAUYOBKZJZNUYLUYNUYOBVAUDVUJUYJVULUYKVUJVAYNBKJZVAUWMJZHUYJYNXFBVAUPVUMY
    NVUNUXQYNBVAUOBVAEUEZULUGZVULVAYOBKJZVAUWPJZHUYKYOXJBVAUPVUQYOVURUXTYOBVAUOBVAFUEZULUGZUFUGUGUQU
    YMVEUYJTKJZVEUYKTKJZNUYBUYJUYKTVEUDVVAUXRVVBUYAVVAVEUUIJZVEUXQTKJZHUXRYNUXQTVEUPVVCUXPVVDUXQTVEC
    UEZUXQTVEUOULUGZVVBVEUUKJZVEUXTTKJZHUYAYOUXTTVEUPVVGUXSVVHUXTTVEDUEZUXTTVEUOULUGZUFUGZUGUGZVGUGV
    HUYDUXNVEUYDUXPVDEJZHZUXSVDFJZHZNZVDKUAZUXNUYBVVQVAVDVDUYCJZVDUXRVAKJZVDUYAVAKJZNVVQUXRUYAVAVDUD
    VVTVVNVWAVVPVVTVDUXPVAKJZVDUXQVAKZJZHVVNUXPUXQVAVDUPVWBUXPVWDVVMUXPVAVDUOVAVDEUEULUGVWAVDUXSVAKJ
    ZVDUXTVAKZJZHVVPUXSUXTVAVDUPVWEUXSVWGVVOUXSVAVDUOVAVDFUEULUGUFUGZVHZVVQUXMVDVVQVDVEUXJTKJZVAKJZU
    XMVWKVVQVWKVVSVVQVWJUYBVAVDVWJVEUXHTKJZVEUXITKJZNUYBUXHUXITVEUDVWLUXRVWMUYAVWLVEVAUYSBKJZTKJZUXR
    UXHVWNTVEXGABTVAUSUQVWOVVAUXRVWNUYJTVEVWNVUJUYJUYSUYNBVAVUDUQVUPUGUQVVFUGUGVWMVEVAUYTBKJZTKJZUYA
    UXIVWPTVEXKABTVAUSUQVWQVVBUYAVWPUYKTVEVWPVULUYKUYTUYOBVAVUHUQVUTUGUQVVJUGUGUFUGUQVWHUGURUXMVWKUX
    JTVAVEVDUSURUGVGUGVGUGUXLUXOVEVDUXKVCURUGXMUXLTVAXHXLVIURUGUGUFUXDVDVEUXCSJZVDKUAZVEKUAZYAVEVDUX
    CVCVWTVDVEXTSJZVDKUAZVEKUAZYAVWSVXBVEVWRVXAVDVWRVDVEUXBTKJZVAKJZVXAUXBTVAVEVDUSVXEXDVVQNZVXAVXEV
    DXDUYBNZVAKJZVXFVXDVXGVAVDVXDVEXDTKJZUYFNVXGXDUXATVEUDVXIXDUYFUYBXDTVEUOVVLUFUGUQVXHVDXDVAKJZVVS
    NVXFXDUYBVAVDUDVXJXDVVSVVQXDVAVDUOVWHUFUGUGVXFVDVEUVCJZBKJZVXAVXLVXFVXLVDXDUXPXFHZUXSXJHZNZNZBKJ
    ZVXFVXKVXPBVDVXKVEUVKJZVEUVMJZNVXPXDXRAVEUDVXRXDVXSVXOXDAVEUOVXSVEUVOJZVEUVQJZNVXOXGXKAVEUDVXTVX
    MVYAVXNVXTVEUVSJZVEUWAJZHVXMXEXFAVEUPVYBUXPVYCXFAVECUEZXFAVEUOULUGVYAVEUWCJZVEUWEJZHVXNXIXJAVEUP
    VYEUXSVYFXJAVEDUEZXJAVEUOULUGUFUGUFUGUQVXQVDUWGJZVDVXOBKJZNVXFXDVXOBVDUDVYHXDVYIVVQXDBVDUOVYIVDV
    XMBKZJZVDVXNBKZJZNVVQVXMVXNBVDUDVYKVVNVYMVVPVYKVDUXPBKZJZVDUWMJZHVVNUXPXFBVDUPVYOUXPVYPVVMUXPBVD
    UOBVDEUEULUGVYMVDUXSBKZJZVDUWPJZHVVPUXSXJBVDUPVYRUXSVYSVVOUXSBVDUOBVDFUEULUGUFUGUFUGUGURVXAVXLXS
    ABVEVDUSURUGUGUGVGVGYAVXCVEVDXTVCURUGUGVJUHVKUMXAXNVLUMXAXMXBNZXMXCNZHZXOXAWUAVYTHZWUBWSWUANZWTV
    YTNZHXAWUCNWUDWUEWSXMUXQUXTNZNZVAKZUAZWUAWSVMWUHWSAXEYTHZTKZLZAXIUUAHZTKZLZMZVMEJZVMFJZNZNZNZWSV
    MWUHJZNWUPWSWUSNZNWVAWUPWSWUQHZWURNZWVCWUPWVDDGZWURHZNZWVEWUPXEWUQHZAKZGZXIWURHZAKZGZNZWVHWUPWVI
    WVLNZAKZUAZWVOWUPTWUJWUMNZAKZLZPZWVRWUPWWBAXEQEJZHZXIQFJZHZNZQKLZPZVAVATWWHSJZTKZLZPZOWUPWWBOTVA
    WWHVNWWIWUPWWMWWBWWIWWJVAKZUAZTKZUAZWUPTVAWWHVCWWQVAQVAWULSJZQVAWUOSJZNZQKLZPZWUPWWQVDVEWXASJZVD
    KUAZVEKUAZWXBWWQUYEWXEWWOUYDTVEVEWWPJVEWWKJZVAKUAUYDWWJTVEVAVFWXFUYBVAWXFVEVATWWGAKJZQKJZTKJZUYB
    WWJWXHTVEWWGAQTVAUSZUQWXIUYMUYBWXHUYLTVEWXHVAYNWWCHZYOWWEHZNZQKJZUYLWXGWXMQVAWXGTWWDAKJZTWWFAKJZ
    NWXMWWDWWFATUDWXOWXKWXPWXLWXOVUATWWCAKJZHWXKXEWWCATUPVUAYNWXQWWCVUCWWCATUOULUGWXPVUETWWEAKJZHWXL
    XIWWEATUPVUEYOWXRWWEVUGWWEATUOULUGUFUGUQWXNVAWXKQKJZVAWXLQKJZNUYLWXKWXLQVAUDWXSUYJWXTUYKWXSVAYNQ
    KJZVAWWCQKZJZHUYJYNWWCQVAUPWYAYNWYCUXQYNQVAUOQVAEUEULUGWXTVAYOQKJZVAWWEQKZJZHUYKYOWWEQVAUPWYDYOW
    YFUXTYOQVAUOQVAFUEULUGUFUGUGZUQVVKUGUGVGUGVHUYDWXDVEUYDVVRWXDVWIVVQWXCVDVVQVDVEWWTVAKJZQKJZWXCWY
    IVVQWYIVDUXPWWCHZUXSWWEHZNZQKJZVVQWYHWYLQVDWYHVEWWRVAKJZVEWWSVAKJZNWYLWWRWWSVAVEUDWYNWYJWYOWYKWY
    NVEQVAWUJAKZJZTKJZVAKJZWYJWWRWYRVAVEWUJATVAQUSUQWYSVEVACJZWWCHZVAKJZWYJWYRXUAVAVEWYRQWYTYTHZTKJZ
    XUAWYQXUCTQWYQVAUVSJZVAYTAKZJZHXUCXEYTAVAUPXUEWYTXUGYTAVACUEZYTAVAUOULUGUQXUDQWYTTKJZQUUNJZHXUAW
    YTYTTQUPXUIWYTXUJWWCWYTTQUOTQEUEULUGUGUQXUBVEWYTVAKZJZVEWWCVAKJZHWYJWYTWWCVAVEUPXULUXPXUMWWCVAVE
    CUEWWCVAVEUOULUGUGUGWYOVEQVAWUMAKZJZTKJZVAKJZWYKWWSXUPVAVEWUMATVAQUSUQXUQVEVADJZWWEHZVAKJZWYKXUP
    XUSVAVEXUPQXURUUAHZTKJZXUSXUOXVATQXUOVAUWCJZVAUUAAKZJZHXVAXIUUAAVAUPXVCXURXVEUUAAVADUEZUUAAVAUOU
    LUGUQXVBQXURTKJZQUUPJZHXUSXURUUATQUPXVGXURXVHWWEXURTQUOTQFUEULUGUGUQXUTVEXURVAKZJZVEWWEVAKJZHWYK
    XURWWEVAVEUPXVJUXSXVKWWEVAVEDUEWWEVAVEUOULUGUGUGUFUGUQWYMVDWYJQKJZVDWYKQKJZNVVQWYJWYKQVDUDXVLVVN
    XVMVVPXVLVDUXPQKJZVDWYBJZHVVNUXPWWCQVDUPXVNUXPXVOVVMUXPQVDUOQVDEUEULUGXVMVDUXSQKJZVDWYEJZHVVPUXS
    WWEQVDUPXVPUXSXVQVVOUXSQVDUOQVDFUEULUGUFUGUGURWXCWYIWWTVAQVEVDUSURUGVGUGVGUGWXBWXEVEVDWXAVCURUGW
    UPWXBVAQWULWUOVIURUGUGWWMVDVEWWLSJZVDKUAZVEKUAZWWBVEVDWWLVCXVTVDVEWWASZJZVDKUAZVEKUAZWWBXVSXWCVE
    XVRXWBVDXVRVDVEWWNJZTKJZXWBWWJVATVEVDUSXWFVDCJZVEEJZHZVDDJZVEFJZHZNZXWBXWFVDYNXWHHZYOXWKHZNZTKJZ
    XWMXWEXWPTVDXWEVEWXHVAKJZXWPWWJWXHVAVEWXJUQXWRVEUYLVAKJZXWPWXHUYLVAVEWYGUQXWSVEUYJVAKJZVEUYKVAKJ
    ZNXWPUYJUYKVAVEUDXWTXWNXXAXWOXWTVEYNVAKJZVEVWCJZHXWNYNUXQVAVEUPXXBYNXXCXWHYNVAVEUOVAVEEUEULUGXXA
    VEYOVAKJZVEVWFJZHXWOYOUXTVAVEUPXXDYOXXEXWKYOVAVEUOVAVEFUEULUGUFUGUGUGUQXWQVDXWNTKJZVDXWOTKJZNXWM
    XWNXWOTVDUDXXFXWIXXGXWLXXFVDUUIJZVDXWHTKJZHXWIYNXWHTVDUPXXHXWGXXIXWHTVDCUEZXWHTVDUOULUGXXGVDUUKJ
    ZVDXWKTKJZHXWLYOXWKTVDUPXXKXWJXXLXWKTVDDUEZXWKTVDUOULUGUFUGUGXWMVDVEWVSTKZJZAKZJZXWBXXQXWMXXQVDX
    EXWHHZXIXWKHZNZAKZJZXWMXXOXXTAVDXXOVEWUKJZVEWUNJZNXXTWUJWUMTVEUDXYCXXRXYDXXSXYCVEXETKZJZVEUUNJZH
    XXRXEYTTVEUPXYFXEXYGXWHXETVEUOTVEEUEZULUGXYDVEXITKZJZVEUUPJZHXXSXIUUATVEUPXYJXIXYKXWKXITVEUOTVEF
    UEZULUGUFUGZUQXYBVDXXRAKZJZVDXXSAKZJZNXWMXXRXXSAVDUDXYOXWIXYQXWLXYOVDUVSJZVDXWHAKZJZHXWIXEXWHAVD
    UPXYRXWGXYTXWHAVDCUEZXWHAVDUOULUGXYQVDUWCJZVDXWKAKZJZHXWLXIXWKAVDUPYUBXWJYUDXWKAVDDUEZXWKAVDUOUL
    UGUFUGUGURXWBXXQWVSTAVEVDUSURUGUGUGVGVGWWBXWDVEVDWWAVCURUGUGVJUHVOWVTUAZTKZUAZVMYUGJZNWWBWVRNVMY
    UGUBYUHWWBYUIWVRYUHVAXWAJZVAKUAZVEKUAZWWBYUHXYAUAZVEKUAYULYUFYUMTVEVEYUGJXXPUAYUMWVSTVEAVFXXOXXT
    AXYMVGUGVHYUMYUKVEYUMWYTXWHHZXURXWKHZNZVAKUAYUKXXTYUPAVAVAXYAJZVAXYNJZVAXYPJZNYUPXXRXXSAVAUDYURY
    UNYUSYUOYURXUEVAXYSJZHYUNXEXWHAVAUPXUEWYTYUTXWHXUHXWHAVAUOULUGYUSXVCVAYUCJZHYUOXIXWKAVAUPXVCXURY
    VAXWKXVFXWKAVAUOULUGUFUGZVHYUPYUJVAYUPVAXXPJZYUJYVCYUPYVCYUQYUPXXOXXTAVAXYMUQYVBUGURYUJYVCWVSTAV
    EVAUSURUGVGUGVGUGWWBYULVEVAWWAVCURUGYUIVMXXNJZAKUAWVRWVSTVMAVFYVDWVPAYVDVMWUKJZVMWUNJZNWVPWUJWUM
    TVMUDYVEWVIYVFWVLYVEVMXYEJZVMUUNJZHWVIXEYTTVMUPYVGXEYVHWUQXETVMUOTVMEUEULUGYVFVMXYIJZVMUUPJZHWVL
    XIUUATVMUPYVIXIYVJWURXITVMUOTVMFUEULUGUFUGVGUGUFUHUNWVJWVMIZWVONWVRWVONWVJWVMVPYVKWVRWVOWVOYVKTW
    VJJZTWVMJZNZTKUAZWVRTWVJWVMUKYVOYNWUQHZYOWURHZNZTKUAZWVRYVNYVRTYVLYVPYVMYVQYVLVUATWUQAKZJZHYVPXE
    WUQATUPVUAYNYWAWUQVUCWUQATUOULUGYVMVUETWURAKZJZHYVQXIWURATUPVUEYOYWCWURVUGWURATUOULUGUFZVGWVRYVS
    WVPYVRATTWVQJYVNYVRWVIWVLATUDYWDUGVHURUGUGWVOUCUFUHUNWVKWVDWVNWVGWVKWVDYVPTKZGZWVDOWVKWVDOWUQTCV
    QYWFWVKWVDWVDYWFVEYWEJZVRZVEKUAZVRZWVKVEYWEVSYWJVEWVJJZVRZVEKUAZVRZWVKYWIYWMYWHYWLVEYWGYWKYWGUXP
    WUQHZYWKYWGVVCVEWUQTKJZHYWOYNWUQTVEUPVVCUXPYWPWUQVVEWUQTVEUOULUGYWKYWOYWKVYBVEYVTJZHYWOXEWUQAVEU
    PVYBUXPYWQWUQVYDWUQAVEUOULUGURUGVTVGVTWVKYWNVEWVJVSURUGUGWVDUCVJUHVKWVNWVGYVQTKZGZWVGOWVNWVGOWUR
    TDVQYWSWVNWVGWVGYWSVEYWRJZVRZVEKUAZVRZWVNVEYWRVSYXCVEWVMJZVRZVEKUAZVRZWVNYXBYXFYXAYXEVEYWTYXDYWT
    UXSWURHZYXDYWTVVGVEWURTKJZHYXHYOWURTVEUPVVGUXSYXIWURVVIWURTVEUOULUGYXDYXHYXDVYEVEYWBJZHYXHXIWURA
    VEUPVYEUXSYXJWURVYGWURAVEUOULUGURUGVTVGVTWVNYXGVEWVMVSURUGUGWVGUCVJUHVOWAUNWVGWURNWVHWVENWVFWURW
    BWVDWVGWURWCUMUNWSWUQWURWDUNWUPWSWUSWEUMWSWSWUTWVBWSUCWUTXMWUSNZWVBWUPXMWUSWUSWUPVEVAVEWULSJZVAV
    EWUOSJZNZVAKLZPZXMVEVAWULWUOVIYXPWFVDYXOSJZWFKUAZVDKZUAZXMVDWFYXOVCYXTVDWFVDXHSJZWFVDXLSJZNZWFKL
    ZPZXMYXTVAVEYYDSJZVAKUAZVEKZUAZYYEYXTWGCJZUXQHZWGDJZUXTHZNZVAKZUAZWGKUAZYYIYXTYYJWFEJZHZYYLWFFJZ
    HZNZWFKUAZWGKUAZYYQYXRUUUCVDWGWGYXSJWGYXQVDKJZWFKUAUUUCYXQVDWGWFVFUUUEUUUBWFUUUEWGWFVDYXNVEKJZVA
    KJZVDKJZUUUBYXQUUUGVDWGYXNVEVAVDWFUSUQUUUHWGXWGYYRHZXWJYYTHZNZVDKJZUUUBUUUGUUUKVDWGUUUGWFXWGUXQH
    ZXWJUXTHZNZVAKJZUUUKUUUFUUUOVAWFUUUFVDYXLVEKJZVDYXMVEKJZNUUUOYXLYXMVEVDUDUUUQUUUMUUURUUUNUUUQVDV
    AVEWYPJZTKJZVEKJZUUUMYXLUUUTVEVDWUJATVEVAUSUQUUVAVDUXRVEKZJZUUUMUUUTUXRVEVDUUUTVAUXPYTHZTKJZUXRU
    UUSUUVDTVAUUUSVYBVEXUFJZHUUVDXEYTAVEUPVYBUXPUUVFYTVYDYTAVEUOULUGUQUUVEVAUXPTKJZVAUUNJZHUXRUXPYTT
    VAUPUUVGUXPUUVHUXQUXPTVAUOTVAEUEULUGUGUQUUVCVDUXPVEKZJZVDUXQVEKZJZHUUUMUXPUXQVEVDUPUUVJXWGUUVLUX
    QVEVDCUEUXQVEVDUOULUGZUGUGUUURVDVAVEXUNJZTKJZVEKJZUUUNYXMUUVOVEVDWUMATVEVAUSUQUUVPVDUYAVEKZJZUUU
    NUUVOUYAVEVDUUVOVAUXSUUAHZTKJZUYAUUVNUUVSTVAUUVNVYEVEXVDJZHUUVSXIUUAAVEUPVYEUXSUUWAUUAVYGUUAAVEU
    OULUGUQUUVTVAUXSTKJZVAUUPJZHUYAUXSUUATVAUPUUWBUXSUUWCUXTUXSTVAUOTVAFUEULUGUGUQUUVRVDUXSVEKZJZVDU
    XTVEKZJZHUUUNUXSUXTVEVDUPUUWEXWJUUWGUXTVEVDDUEUXTVEVDUOULUGZUGUGUFUGUQUUUPWFUUUMVAKJZWFUUUNVAKJZ
    NUUUKUUUMUUUNVAWFUDUUWIUUUIUUWJUUUJUUWIWFXWGVAKJZWFVWCJZHUUUIXWGUXQVAWFUPUUWKXWGUUWLYYRXWGVAWFUO
    VAWFEUEZULUGUUWJWFXWJVAKJZWFVWFJZHUUUJXWJUXTVAWFUPUUWNXWJUUWOYYTXWJVAWFUOVAWFFUEZULUGUFUGZUGUQUU
    ULWGUUUIVDKZJZWGUUUJVDKZJZNUUUBUUUIUUUJVDWGUDUUWSYYSUUXAUUUAUUWSWGXWGVDKZJZWGYYRVDKZJZHYYSXWGYYR
    VDWGUPUUXCYYJUUXEYYRVDWGCUEYYRVDWGUOULUGUUXAWGXWJVDKZJZWGYYTVDKZJZHUUUAXWJYYTVDWGUPUUXGYYLUUXIYY
    TVDWGDUEYYTVDWGUOULUGUFUGZUGUGVGUGVHUUUCYYPWGYYPUUUCYYNUUUBVAWFWFYYOJWFYYKVAKJZWFYYMVAKJZNUUUBYY
    KYYMVAWFUDUUXKYYSUUXLUUUAUUXKWFYYJVAKJZUUWLHYYSYYJUXQVAWFUPUUXMYYJUUWLYYRYYJVAWFUOUUWMULUGUUXLWF
    YYLVAKJZUUWOHUUUAYYLUXTVAWFUPUUXNYYLUUWOYYTYYLVAWFUOUUWPULUGUFUGVHURVGZUGYYIYYQYYGYYPVEWGWGYYHJW
    GYYFVEKJZVAKUAYYPYYFVEWGVAVFUUXPYYNVAUUXPWGVAVEYYCVDKJZWFKJZVEKJZYYNYYFUUXRVEWGYYCVDWFVEVAUSUQUU
    XSWGUYBVEKJZYYNUUXRUYBVEWGUUXRVAUXPYYRHZUXSYYTHZNZWFKJZUYBUUXQUUYCWFVAUUXQVEYYAVDKJZVEYYBVDKJZNU
    UYCYYAYYBVDVEUDUUYEUUYAUUYFUUYBUUYEVEWFVDUVOJZBKJZVDKJZUUYAYYAUUYHVDVEXGABVDWFUSUQUUYIVEUUWRJZUU
    YAUUYHUUUIVDVEUUYHWFXWGXFHZBKJZUUUIUUYGUUYKBWFUUYGXYRVDUWAJZHUUYKXEXFAVDUPXYRXWGUUYMXFYUAXFAVDUO
    ULUGUQUUYLWFXWGBKJZWFUWMJZHUUUIXWGXFBWFUPUUYNXWGUUYOYYRXWGBWFUOBWFEUEULUGZUGUQUUYJVEUUXBJZVEUUXD
    JZHUUYAXWGYYRVDVEUPUUYQUXPUUYRYYRVDVECUEYYRVDVEUOULUGUGUGUUYFVEWFVDUVQJZBKJZVDKJZUUYBYYBUUYTVDVE
    XKABVDWFUSUQUVUAVEUUWTJZUUYBUUYTUUUJVDVEUUYTWFXWJXJHZBKJZUUUJUUYSUVUCBWFUUYSYUBVDUWEJZHUVUCXIXJA
    VDUPYUBXWJUVUEXJYUEXJAVDUOULUGUQUVUDWFXWJBKJZWFUWPJZHUUUJXWJXJBWFUPUVUFXWJUVUGYYTXWJBWFUOBWFFUEU
    LUGZUGUQUVUBVEUUXFJZVEUUXHJZHUUYBXWJYYTVDVEUPUVUIUXSUVUJYYTVDVEDUEYYTVDVEUOULUGUGUGUFUGUQUUYDVAU
    UYAWFKJZVAUUYBWFKJZNUYBUUYAUUYBWFVAUDUVUKUXRUVULUYAUVUKVAUXPWFKJZVAYYRWFKJZHUXRUXPYYRWFVAUPUVUMU
    XPUVUNUXQUXPWFVAUOWFVAEUEULUGUVULVAUXSWFKJZVAYYTWFKJZHUYAUXSYYTWFVAUPUVUOUXSUVUPUXTUXSWFVAUOWFVA
    FUEULUGUFUGUGUQUUXTWGUUVBJZWGUUVQJZNYYNUXRUYAVEWGUDUVUQYYKUVURYYMUVUQWGUUVIJZWGUUVKJZHYYKUXPUXQV
    EWGUPUVUSYYJUVUTUXQVEWGCUEUXQVEWGUOULUGUVURWGUUWDJZWGUUWFJZHYYMUXSUXTVEWGUPUVVAYYLUVVBUXTVEWGDUE
    UXTVEWGUOULUGUFUGUGUGVGUGVHURZUGYYEYYIVEVAYYDVCURZUGXMYYEVDWFXHXLVIURZUGUGUGWUSUCUFWVBYXKWVBVMXM
    VAKZJZVMWUFVAKZJZNYXKXMWUFVAVMUDUVVGXMUVVIWUSXMVAVMUOUVVIVMVWCJZVMVWFJZNWUSUXQUXTVAVMUDUVVJWUQUV
    VKWURVAVMEUEVAVMFUEUFUGUFUGURUGUFUHWHWUIWUAXMTXFXJNZBKZJZNZTKUAZXMUVVMUAZNZOWUIWUAOXMTUVVMWIUVVP
    WUIUVVRWUAUVVPXMUUBNZTKUAZWUIUVVOUVVSTXMXMUVVNUUBXMUCZUVVNTUWMJZTUWPJZNUUBXFXJBTUDUVWBYTUVWCUUAB
    TEUEZBTFUEZUFUGUFVGWUIUVVTWUGUVVSVATTWUHJTUVVFJZTUVVHJZNUVVSXMWUFVATUDUVWFXMUVWGUUBXMVATUOZUVWGT
    VWCJZTVWFJZNUUBUXQUXTVATUDUVWIYTUVWJUUAVATEUEVATFUEUFUGUFUGVHURUGXMXMUVVQXCUVWAUVVQUUDXCUUDUVVQU
    UBUVVLTBBUUCJBUUNJZBUUPJZNUVVLYTUUATBUDUVWKXFUVWLXJTBEUETBFUEUFUGVHURXCUUDUVBURUGUFVJUHVOUNWTXMW
    YTXURNZNZVAKZUAZVYTWTWJUVWOWTTVUILZTVUKLZMZWJCJZWJDJZNZNZNZWTWJUVWOJZNUVWSWTUVXBNZNUVXDUVWSUVWTW
    TUVXANNZUVXFUVWSUVWTWTHZUVXANZUVXGUVWSUVXHUVXAFGZHZNZUVXIUVWSUVWTXFHZBKZGZUVXAXJHZBKZGZNZUVXLUVW
    SUVXMUVXPNZBKZUAZUVXSUYQUAZTKZUAZWJUVYDJZNUVWSUVYBNWJUVYDUBUVYEUVWSUVYFUVYBUVYEVEVAVEUVWQSJZVAVE
    UVWRSJZNZVAKLZPZUVWSUVYEWFVDUVYJSJZWFKUAZVDKZUAZUVYKUVYEUUYKUVUCNZBKZUAZVDKUAUVYOUVYCUVYRTVDVDUV
    YDJVDUYPTKZJZBKUAUVYRUYPTVDBVFUVYTUVYPBUVYTVDUYNTKZJZVDUYOTKZJZNUVYPUYNUYOTVDUDUWUBUUYKUWUDUVUCU
    WUBXXHVDXFTKZJZHUUYKYNXFTVDUPXXHXWGUWUFXFXXJXFTVDUOULUGUWUDXXKVDXJTKZJZHUVUCYOXJTVDUPXXKXWJUWUHX
    JXXMXJTVDUOULUGUFUGVGUGVHUVYRUVYMVDUVYRUUUKWFKUAUVYMUVYPUUUKBWFWFUVYQJUUYLUVUDNUUUKUUYKUVUCBWFUD
    UUYLUUUIUVUDUUUJUUYPUVUHUFUGVHUUUKUVYLWFUUUKWFVDUVYIVEKJZVAKJZUVYLUWUJUUUKUWUJUUUPUUUKUWUIUUUOVA
    WFUWUIVDUVYGVEKJZVDUVYHVEKJZNUUUOUVYGUVYHVEVDUDUWUKUUUMUWULUUUNUWUKVDVAVEUWUAJZBKJZVEKJZUUUMUVYG
    UWUNVEVDUYNTBVEVAUSUQUWUOUUVCUUUMUWUNUXRVEVDUWUNVAVYJJZUXRUWUMVXMBVAUWUMVVCVEUWUEJZHVXMYNXFTVEUP
    VVCUXPUWUQXFVVEXFTVEUOULUGUQUWUPVAVYNJZVUNHUXRUXPXFBVAUPUWURUXPVUNUXQUXPBVAUOVUOULUGUGUQUUVMUGUG
    UWULVDVAVEUWUCJZBKJZVEKJZUUUNUVYHUWUTVEVDUYOTBVEVAUSUQUWVAUUVRUUUNUWUTUYAVEVDUWUTVAVYLJZUYAUWUSV
    XNBVAUWUSVVGVEUWUGJZHVXNYOXJTVEUPVVGUXSUWVCXJVVIXJTVEUOULUGUQUWVBVAVYQJZVURHUYAUXSXJBVAUPUWVDUXS
    VURUXTUXSBVAUOVUSULUGUGUQUUWHUGUGUFUGUQUUWQUGZURUVYLUWUJUVYIVEVAVDWFUSZURUGVGUGVGUGUVYKUVYOVDWFU
    VYJVCZURUGUVWSUVYKVEVAUVWQUVWRVIZURUGUVYFWJUVYSJZBKUAUVYBUYPTWJBVFUWVIUVXTBUWVIWJUWUAJZWJUWUCJZN
    UVXTUYNUYOTWJUDUWVJUVXMUWVKUVXPUWVJWJUUIJZWJUWUEJZHUVXMYNXFTWJUPUWVLUVWTUWVMXFTWJCUEXFTWJUOULUGU
    WVKWJUUKJZWJUWUGJZHUVXPYOXJTWJUPUWVNUVXAUWVOXJTWJDUEXJTWJUOULUGUFUGVGUGUFUHUVXNUVXQIZUVXSNUVYBUV
    XSNUVXNUVXQVPUWVPUVYBUVXSUVXSUWVPTUVXNJZTUVXQJZNZTKUAZUVYBTUVXNUVXQUKUWVTUVWTYTHZUVXAUUAHZNZTKUA
    ZUVYBUWVSUWWCTUWVQUWWAUWVRUWWBUWVQTUVWTBKZJZUVWBHUWWAUVWTXFBTUPUWWFUVWTUVWBYTUVWTBTUOUVWDULUGUWV
    RTUVXABKZJZUVWCHUWWBUVXAXJBTUPUWWHUVXAUVWCUUAUVXABTUOUVWEULUGUFZVGUVYBUWWDUVXTUWWCBTTUVYAJUWVSUW
    WCUVXMUVXPBTUDUWWIUGVHURUGUGUVXSUCUFUHUNUVXOUVXHUVXRUVXKUVXOUVXHUWWATKZGZUVXHOUVXOUVXHOUVWTTEWKU
    WWKUVXOUVXHUVXHUWWKVEUWWJJZVRZVEKUAZVRZUVXOVEUWWJVSUWWOVEUVXNJZVRZVEKUAZVRZUVXOUWWNUWWRUWWMUWWQV
    EUWWLUWWPUWWLUVWTXWHHZUWWPUWWLVEUVWTTKJZXYGHUWWTUVWTYTTVEUPUWXAUVWTXYGXWHUVWTTVEUOXYHULUGUWWPUWW
    TUWWPVEUWWEJZVEUWMJZHUWWTUVWTXFBVEUPUWXBUVWTUWXCXWHUVWTBVEUOBVEEUEULUGURUGVTVGVTUVXOUWWSVEUVXNVS
    URUGUGUVXHUCVJUHVKUVXRUVXKUWWBTKZGZUVXKOUVXRUVXKOUVXATFWKUWXEUVXRUVXKUVXKUWXEVEUWXDJZVRZVEKUAZVR
    ZUVXRVEUWXDVSUWXIVEUVXQJZVRZVEKUAZVRZUVXRUWXHUWXLUWXGUWXKVEUWXFUWXJUWXFUVXAXWKHZUWXJUWXFVEUVXATK
    JZXYKHUWXNUVXAUUATVEUPUWXOUVXAXYKXWKUVXATVEUOXYLULUGUWXJUWXNUWXJVEUWWGJZVEUWPJZHUWXNUVXAXJBVEUPU
    WXPUVXAUWXQXWKUVXABVEUOBVEFUEULUGURUGVTVGVTUVXRUWXMVEUVXQVSURUGUGUVXKUCVJUHVOWAUNUVXKUVXANUVXLUV
    XINUVXAUVXJWLUVXHUVXKUVXAWCUMUNUVWTWTUVXAWDUNUVWTWTUVXAWEUNUVWSWTUVXBWEUMWTWTUVXCUVXEWTUCUVXCXMU
    VXBNZUVXEUVWSXMUVXBUVXBUVWSUVYKXMUWVHUVYKUVYOXMUWVGUVYOYYEXMUVYOYYIYYEUVYOYYQYYIUVYOUUUDYYQUVYMU
    UUCVDWGWGUVYNJWGUVYLVDKJZWFKUAUUUCUVYLVDWGWFVFUWXSUUUBWFUWXSWGUWUJVDKJZUUUBUVYLUWUJVDWGUWVFUQUWX
    TUUULUUUBUWUJUUUKVDWGUWVEUQUUXJUGUGVGUGVHUUXOUGUVVCUGUVVDUGUVVEUGUGUGUVXBUCUFUVXEUWXRUVXEWJUVVFJ
    ZWJUVWMVAKZJZNUWXRXMUVWMVAWJUDUWYAXMUWYCUVXBXMVAWJUOUWYCWJXUKJZWJXVIJZNUVXBWYTXURVAWJUDUWYDUVWTU
    WYEUVXAVAWJCUEVAWJDUEUFUGUFUGURUGUFUHWHUVWPVYTXMTXEXINZAKZJZNZTKUAZXMUWYGUAZNZOUVWPVYTOXMTUWYGWI
    UWYJUVWPUWYLVYTUWYJXMYPNZTKUAZUVWPUWYIUWYMTXMXMUWYHYPUVWAUWYHVUAVUENYPXEXIATUDVUAYNVUEYOVUCVUGUF
    UGUFVGUVWPUWYNUVWNUWYMVATTUVWOJUVWFTUWYBJZNUWYMXMUVWMVATUDUVWFXMUWYOYPUVWHUWYOTXUKJZTXVIJZNYPWYT
    XURVATUDUWYPYNUWYQYOVATCUEVATDUEUFUGUFUGVHURUGXMXMUWYKXBUVWAUWYKYRXBYRUWYKYPUWYFTAAYQJAUUIJZAUUK
    JZNUWYFYNYOTAUDUWYRXEUWYSXITACUETADUEUFUGVHURXBYRUVAURUGUFVJUHVOUNUIWSWTWUAVYTUJUMWUAVYTWMUNXMXB
    XCWNUNWOXAXAXPXQXAUCXPXNVRXOVRWPVRZXQXNXOWQZUWYTXPXQXPUWYTUXUAURXQXPXDXMWRURUGUGUFUH $.
$}

$( q12_1: PM *12.1, Vol. I (1910) p. 174; Lean PM.q12_1 at ind. $)
${
  $d f! ph $.
  q12_1 $p |- ( ex ( \ f! . ( fiff ph ( \ x . ( f! x ) ) ) ) ) $=
    ( ax-12.1 )
    ABCD $.
$}

$( q12_11: PM *12.11, Vol. I (1910) p. 174; Lean PM.q12_11 at ind, ind. $)
${
  $d f!! i $.
  $d f!! ph2 $.
  $d f!! t $.
  $d f!! u $.
  $d f!! v $.
  $d f!! x!! $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x!! $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u x!! $.
  $d u y $.
  $d v x $.
  $d v x!! $.
  $d v y $.
  $d x x!! $.
  $d x y $.
  $d x!! y $.
  q12_11 $p |- ( ex ( \ f!! . ( fiff2 ph2 ( \ x . ( \ y . ( f!! x y ) ) ) ) ) ) $=
    ( v.u v.v tap2 wap wapp2 wb tlam wall tlam-p2 wex-p2 tlam2 wfiff2 ax-12.11 v.x_pp wap-p2 wn
    wall-p2 df-ex-p2 wall2 v.i v.t cv-ball00 bt-iff0 cv-bap2a cv-bapp2a cv-iff cv-trans cv-all0
    cv-cbv0 cv-bap0 cv-bapp2b cv-bl2 cv-red0 cv-sym df-all2 df-fiff2 cv-red-p2 cv-neg cv-all-p2
    cv-mp )
    EFDGHZFECIZJZEKLZFKZLZCMZNZDAABCIZBKOZPZCMZNZFECDQVLRVKSZTZRMUAZTZVQRVKUBWARVPSZTZRMUAZTZVQVTWDV
    SWCRVRWBVJVOCRVJFVEEFVNGHZJZEKOZUCZVOVJUDUEWHGHZUDKLZUEKLZWIVJEUEDGZHZUEECIZJZEKZLZUEKLWLVHWRFUE
    UEVIHUEVGFKHZEKLWRVGFUEEUFWSWPEWSUEVEFKHZUEVFFKHZJWPVEVFFUEUGWTWNXAWOFEUEDUHZFUEECUIZUJUKULUKUMW
    RWKUEWRUDWMHZUEUDCIZJZUDKLWKWPXFEUDUDWQHZUDWNEKHZUDWOEKHZJXFWNWOEUDUGXHXDXIXEEUDWMUNEUDUECUOUJUK
    ZUMXFWJUDXFUDUEWGFKHZEKHZWJXLXFXLXGXFXKWPEUDXKWTUEWFFKHZJWPVEWFFUEUGWTWNXMWOXBXMUEEFVMAKHZBKHZFK
    HZWOWFXOFUEVMABFEUPUQXPXAWOXOVFFUEXOEFBCIZBKHVFXNXQBEAFBCUIUQBEFCUOUKUQXCUKUKUJUKUQXJUKURWJXLWGF
    EUEUDUPURUKULUKULUKWIWLUEUDWHUSURUKVOWIFEDVNUTURUKVAVBVCVBVQWERVPUBURUKUKVD $.
$}

$( q13_1: PM *13.1, Vol. I (1910) p. 177; Lean PM.q13_1 at ind. $)
${
  $d ph! w! $.
  $d w! x $.
  $d w! y $.
  q13_1 $p |- ( ( x = y ) <-> ( fimp ( \ ph! . ( ph! x ) ) ( \ ph! . ( ph! y ) ) ) ) $=
    ( wident wb wapp1 tlam-p1 wfimp-p1 t4_2 cv-refl v.w_p wi wall-p1 df-ident wap-p1 cv-bapp1
    cv-sym cv-imp cv-all1 df-fimp-p1 cv-trans cv-iff cv-mp )
    ABDZUDEUDACFCGZBCFCGZHZEUDIUDUDUDUGUDJUDAKFZBKFZLZKGMZUGABKNUKKUEOZKUFOZLZKGMZUGUJUNKUHULUIUMULU
    HACKPQUMUIBCKPQRSUGUOKUEUFTQUAUAUBUC $.
$}

$( q10_11-p1: PM *10.11, Vol. I (1910) p. 145; Lean PM.q10_11 at p1. $)
${
  $d ph' y! $.
  q10_11-p1.1 $e |- ( ph' y! ) $.
  q10_11-p1 $p |- ( all ph' ) $=
    ( ax-10.11-p1 )
    ABCD $.
$}

$( q10_1-p1: PM *10.1, Vol. I (1910) p. 145; Lean PM.q10_1 at p1. $)
${
  q10_1-p1 $p |- ( ( all ph' ) -> ( ph' y! ) ) $=
    ( ax-10.1-p1 )
    ABC $.
$}

$( q10_12-p1: PM *10.12, Vol. I (1910) p. 146; Lean PM.q10_12 at p1. $)
${
  $d p x! $.
  $d ph' x! $.
  q10_12-p1 $p |- ( ( all ( \ x! . ( p \/ ( ph' x! ) ) ) ) -> ( p \/ ( all ph' ) ) ) $=
    ( ax-10.12-p1 )
    ABCD $.
$}

$( q10_2-p1: PM *10.2, Vol. I (1910) p. 147; Lean PM.q10_2 at p1. $)
${
  $d p w! $.
  $d p x! $.
  $d p y! $.
  $d ph' w! $.
  $d ph' x! $.
  $d ph' y! $.
  $d w! y! $.
  $d x! y! $.
  q10_2-p1 $p |- ( ( all ( \ x! . ( p \/ ( ph' x! ) ) ) ) <-> ( p \/ ( all ph' ) ) ) $=
    ( wap-p1 wo tlam-p1 wall-p1 q10_12-p1 v.y_p wi v.w_p q10_1-p1 ax-sum ax-mp bt-imp1 cv-bvac1
    cv-bor1 cv-bap1 cv-or cv-trans cv-imp cv-sym cv-mp q10_11-p1 wn cv-refl df-imp cv-all1
    cv-cbv1 qiffI )
    ABCDZEZBFZGZACGZEZABCHUPAICDZEZIFZGZJZUPUNJUPURJZIFZGZVAKVCUPAKCDZEZJZKVCDZUOVEJVGKCLAUOVEMNVHVG
    VHKUPIFZDZKUSDZJVGUPURIKOVJUPVKVFUPIKPVKKAIFZDZKUQIFZDZEVFAUQIKQVMAVOVEAIKPIKCRSTUATUBUCUDUPUEZB
    USDZEZBFGZVPUTEZJVDVAJVPBUSHVSVDVTVAVSUPULJZBFGZVDVRWABVRVPULEZWAVPVPVQULVPUFVQBVLDZBVNDZEULAUQI
    BQWDAWEUKAIBPIBCRSTZSWAWCUPULUGUBTUHVDWBVBWAIBBVCDBVIDZVQJWAUPURIBOWGUPVQULUPIBPWFUATUIUBTVAVTUP
    UTUGUBUAUCNUPUPUTUNUPUFUNUTULURBIIUMDIABFDZIUKBFDZEURAUKBIQWHAWIUQABIPBICRSTUIUBUAUCUJ $.
$}

$( q10_21-p1: PM *10.21, Vol. I (1910) p. 147; Lean PM.q10_21 at p1. $)
${
  $d p x! $.
  $d ph' x! $.
  q10_21-p1 $p |- ( ( all ( \ x! . ( p -> ( ph' x! ) ) ) ) <-> ( p -> ( all ph' ) ) ) $=
    ( wn wap-p1 wo tlam-p1 wall-p1 wb wi q10_2-p1 df-imp cv-sym cv-all1 cv-iff cv-mp )
    ADZBCEZFZBGHZQCHZFZIARJZBGHZAUAJZIQBCKTUDUBUESUCBUCSARLMNUEUBAUALMOP $.
$}

$( q10_11_21-p1: a lemma of the Lean repository; Lean PM.q10_11_21 at p1. $)
${
  $d p w! $.
  $d p x! $.
  $d p y! $.
  $d ph' w! $.
  $d ph' x! $.
  $d ph' y! $.
  $d w! y! $.
  $d x! y! $.
  q10_11_21-p1.1 $e |- ( p -> ( ph' y! ) ) $.
  q10_11_21-p1 $p |- ( p -> ( all ph' ) ) $=
    ( wap-p1 wi tlam-p1 wall-p1 v.w_p bt-imp1 cv-bvac1 cv-bap1 cv-imp cv-trans cv-sym cv-mp
    q10_11-p1 cv-cbv1 v.x_p wb q10_21-p1 cv-refl cv-iff qiffMp ax-mp )
    ABCEZFZBGZHZACHFZAICEZFZIGZHZUIBUMUGBUMEZDUOUGUOBAIGEZBUKIGEZFUGAUKIBJUPAUQUFAIBKIBCLMNOPQUIUNUG
    ULBIIUHEIABGZEZIUFBGZEZFULAUFBIJUSAVAUKABIKBICLMNROPUIUJASCEZFZSGHZUJTUIUJTASCUAVDUIUJUJUIVDUGVC
    BSSUHESUREZSUTEZFVCAUFBSJVEAVFVBABSKBSCLMNROUJUBUCPUDUE $.
$}

$( q10_14-p1: PM *10.14, Vol. I (1910) p. 146; Lean PM.q10_14 at p1. $)
${
  q10_14-p1 $p |- ( ( ( all ph' ) /\ ( all ps' ) ) -> ( ( ph' y! ) /\ ( ps' y! ) ) ) $=
    ( wall-p1 wap-p1 wi wa q10_1-p1 q10_13 t3_47 ax-mp )
    BDZABEZFZCDZACEZFZGLOGMPGFNQABHACHILOMPJK $.
$}

$( q10_27-p1: PM *10.27, Vol. I (1910) p. 149; Lean PM.q10_27 at p1. $)
${
  $d ph' w! $.
  $d ph' z! $.
  $d ps' w! $.
  $d ps' z! $.
  q10_27-p1 $p |- ( ( fimp ph' ps' ) -> ( ( all ph' ) -> ( all ps' ) ) ) $=
    ( wfimp-p1 wall-p1 wa wi v.w_p wap-p1 v.z_p tlam-p1 q10_14-p1 df-fimp-p1 cv-sym cv-refl
    cv-and bt-imp1 cv-bap1 cv-imp cv-trans cv-mp t3_22 qsyl t3_35 q10_11_21-p1 t3_3 ax-mp )
    ABCZADZEZBDZFUGUHUJFFUIGBUIGAHZUKGBHZFZEZULUIUMUKEZUNIAHZIBHZFIJZDZUHEZGURHZUKEZFUIUOFGURAKUTUIV
    BUOUSUGUHUHUGUSIABLMUHNOVAUMUKUKVAGUPIJHZGUQIJHZFUMUPUQIGPVCUKVDULIGAQIGBQRSUKNORTUMUKUAUBUKULUC
    UBUDUGUHUJUEUF $.
$}

$( q10_28-p1: PM *10.28, Vol. I (1910) p. 150; Lean PM.q10_28 at p1. $)
${
  $d ph' w! $.
  $d ph' x! $.
  $d ph' y! $.
  $d ps' w! $.
  $d ps' x! $.
  $d ps' y! $.
  $d w! y! $.
  $d x! y! $.
  q10_28-p1 $p |- ( ( fimp ph' ps' ) -> ( ( ex ph' ) -> ( ex ps' ) ) ) $=
    ( wfimp-p1 v.y_p wap-p1 wn tlam-p1 wall-p1 wi wex-p1 v.w_p v.x_p q10_1-p1 df-fimp-p1 cv-sym
    bt-imp1 cv-bap1 cv-imp cv-trans cv-mp t2_16 qsyl cv-refl cv-bneg1 cv-neg q10_11_21-p1
    q10_27-p1 cv-all1 cv-cbv1 df-ex-p1 )
    ABCZDBEZFZDGZHZDAEZFZDGZHZIZAJZBJZIZUKUMUQIZDGZHZUTUKKVEUKKBEZFZKAEZFZIZIUKKVEEZIUKVIVGIZVKLAEZL
    BEZILGZHZKVPEZIUKVMIKVPMVQUKVRVMUKVQLABNOVRKVNLGEZKVOLGEZIVMVNVOLKPVSVIVTVGLKAQLKBQRSRTVIVGUAUBU
    KUKVKVLUKUCVLVKVLKUNEZKUREZIVKUMUQDKPWAVHWBVJWAKULDGZEZFVHULDKUDWDVGDKBQUESWBKUPDGZEZFVJUPDKUDWF
    VIDKAQUESRSORTUFUNURCZUTIVFUTIUNURUGWGVFUTUTWGLUNEZLUREZIZLGHZVFLUNURNWKVOFZVNFZIZLGHZVFWJWNLWHW
    LWIWMWHLWCEZFWLULDLUDWPVODLBQUESWILWEEZFWMUPDLUDWQVNDLAQUESRZUHVFWOVDWNDLLVEEWJWNUMUQDLPWRSUIOSS
    UTUCZRTUBUTUSFZUOFZIZIUTVCIUOUSUAUTUTXBVCWSWTVAXAVBVAWTDAUJOVBXADBUJORRTUB $.
$}

$( q10_11_28-p1: a lemma of the Lean repository; Lean PM.q10_11_28 at p1. $)
${
  $d ph' x! $.
  $d ph' y! $.
  $d ps' x! $.
  $d ps' y! $.
  $d x! y! $.
  q10_11_28-p1.1 $e |- ( ( ph' x! ) -> ( ps' x! ) ) $.
  q10_11_28-p1 $p |- ( ( ex ph' ) -> ( ex ps' ) ) $=
    ( v.y_p wap-p1 wi tlam-p1 wall-p1 wex-p1 bt-imp1 cv-bap1 cv-imp cv-trans cv-sym cv-mp
    q10_11-p1 wfimp-p1 q10_28-p1 df-fimp-p1 cv-refl ax-mp )
    EBFZECFZGEHZIZBJCJGZAUEABFZACFZGZAUEFZDUKUJUKAUCEHFZAUDEHFZGUJUCUDEAKULUHUMUIEABLEACLMNOPQBCRZUG
    GUFUGGBCSUNUFUGUGEBCTUGUAMPUB $.
$}

$( q10_23-p1: PM *10.23, Vol. I (1910) p. 148; Lean PM.q10_23 at p1. $)
${
  $d g! p $.
  $d g! ph' $.
  $d g! x! $.
  $d p w! $.
  $d p x! $.
  $d p y! $.
  $d ph' ps! $.
  $d ph' w! $.
  $d ph' x! $.
  $d ph' y! $.
  $d ps! x! $.
  $d w! x! $.
  $d x! y! $.
  q10_23-p1 $p |- ( ( all ( \ x! . ( ( ph' x! ) -> p ) ) ) <-> ( ( ex ph' ) -> p ) ) $=
    ( wap-p1 wi tlam-p1 wall-p1 wex-p1 wn v.w_p v.y_p q10_1-p1 cv-refl bt-imp1 cv-bap1 cv-bvac1
    cv-imp cv-trans cv-mp t2_16 qsyl cv-cbv1 cv-sym cv-bneg1 cv-neg q10_11_21-p1 t2_15 v.ps_p
    df-ex-p1 qiffI wb q10_21-p1 cv-all1 cv-iff qiffSymm qiffTrans qiffMpr v.g_p qiffMp t2_17 )
    BCDZAEZBFZGZCHZAEZVDAIZVAIZEZBFZGZVFVDJVJKCDZAEZKFZGZVGJCDZIZEZEVDJVJDZEVOVPAEZVRVOJVNDZEVOVTEJV
    NLVOVOWAVTVOMWAJVLKFZDZJAKFDZEVTVLAKJNWCVPWDAKJCOAKJPQRQSVPATUAVOVDVRVSVDVOVBVMBKKVCDKVABFZDZKAB
    FZDZEVMVAABKNWFVLWHABKCOABKPQRUBUCVSVRVSJVGBFDZJVHBFZDZEVRVGVHBJNWIVGWKVQVGBJPWKJWEDZIVQVABJUDWL
    VPBJCOUERZQRUCQSUFVFVKVFVGWJGZEZVKVFWOWNIZAEZWOEVFWOEWNAUGWQVFWOWOWPVEAAWPUHCDZIZUHFZGZIZVEWNXAX
    AWNWSVHUHBBWTDBWRUHFDZIVHWRUHBUDXCVAUHBCOUERUBUCUEVEXBUHCUIUCRAMZQZWOMZQSWOWQEWOVFEAWNUGWOWOWQVF
    XFXEQSUJVKWOVGBVQJFZDZEZBFGZVGXGGZEZUKVKWOUKVGBXGULXJVKXLWOXIVIBVGVGXHVHVGMZXHBVPJFDZIVHVPJBUDXN
    VAJBCOUERQUMVGVGXKWNXMWNXKVHVQBJWMUBUCQUNSUOUPUQUAVFURVCVFURCDZAEZEVFURVCDZEVFVGXOIZEZXPVFVGVLIZ
    EZKFZGZXSVFYCVFVGXTKFZGZEZYCVFYFYEIZAEZYFEVFYFEYEAUGYHVFYFYFYGVEAAVEYGKCUIUCXDQZYFMZQSYFYHEYFVFE
    AYEUGYFYFYHVFYJYIQSUJYCYFVGBYDDZEZBFGZYFUKYCYFUKVGBYDULYMYCYFYFYMVKYCYLVIBVGVGYKVHXMYKBWBDZIVHVL
    KBUDYNVAKBCOUERZQUMYCVKYAVIKBBYBDBVGKFZDZYKEVIVGXTKBNYQVGYKVHVGKBPYOQRUBUCRYJUNSUOUPUSYCURYBDZEY
    CXSEURYBLYCYCYRXSYCMYRURYPDZURYDDZEXSVGXTKURNYSVGYTXRVGKURPYTURWBDZIXRVLKURUDUUAXOKURCOUERQRQSUA
    XOAUTUAVFVFXPXQVFMXQXPXQURWEDZURWGDZEXPVAABURNUUBXOUUCABURCOABURPQRUCQSUFUJ $.
$}

$( q13_101: PM *13.101, Vol. I (1910) p. 177; Lean PM.q13_101 at ind. $)
${
  $d f! ps $.
  $d f! v $.
  $d f! w! $.
  $d f! x! $.
  $d f! z $.
  $d g! ph! $.
  $d g! ps $.
  $d g! x $.
  $d g! y $.
  $d ph! ps $.
  $d ph! w! $.
  $d ph! x $.
  $d ph! x! $.
  $d ph! y $.
  $d ps v $.
  $d ps w! $.
  $d ps x! $.
  $d ps z $.
  $d v w! $.
  $d v x $.
  $d v z $.
  $d w! x $.
  $d w! y $.
  $d w! z $.
  $d x x! $.
  $d x z $.
  $d x! y $.
  $d x! z $.
  q13_101 $p |- ( ( x = y ) -> ( ( ps x ) -> ( ps y ) ) ) $=
    ( wap v.ph_p wapp1 wb wa tlam-p1 wex-p1 wident wi v.z v.f_p tlam wfiff q12_1 v.x_p wap-p1
    wn wall-p1 df-ex-p1 wall df-fiff v.v bt-iff0 cv-bap0 cv-bapp0 cv-red0 cv-trans cv-iff
    cv-cbv0 cv-refl cv-sym cv-all0 cv-red1 cv-neg cv-all1 cv-mp v.w_p q10_1 cv-imp qcomp
    cv-ball10 bt-iff1 cv-bvac1 cv-bapp1 bt-and1 cv-and q10_11_28-p1 ax-mp v.g_p t4_84 t4_85
    qandI t3_47 t4_22 qsyl t3_27 wo df-and df-iff t2_04 bt-imp1 q10_11-p1 wfimp-p1 q10_27-p1
    df-fimp-p1 cv-cbv1 df-ident q10_23-p1 qiffMp )
    ACDZAEFZGZBCDZBEFZGZHZEIZJZABKZWMWPLZLZCMNFZMOZPZNIZJZXACANFAOZPZNIZJZXIANCQXMRXLSZTZRIUAZTZXIRX
    LUBXQRXHSZTZRIUAZTZXIXPXTXOXSRXNXRXKXGNRXKMCDZMXJDZGZMOZUCZXGMCXJUDYFUECDZUEXFDZGZUEOUCZXGYFYGUE
    NFZGZUEOUCYJYDYLMUEUEYEDUEYBMOZDZUEYCMODZGYLYBYCMUEUFYNYGYOYKMUECUGZYOYHYKYCXEMUEAMNUHUIMUENUHZU
    JUKUJULYLYIUEYGYGYKYHYGUMZYHYKYQUNUKUOUJXGYJUECXFUDZUNUJUJUPUQURUQXIYARXHUBUNUJUJUSUTXHWTCMUTFZM
    OZPZWMAUTFZGZWPBUTFZGZHZLUTXHSZUTWTSZLUUBUUDUUFYBYTGZMOZUCZAUUKDZLUUBUUDLAUUKVAUULUUBUUMUUDUULYG
    UEUUADZGZUEOUCZUUBUULYGUEUTFZGZUEOUCZUUPUUJUURMUEUEUUKDYNUUNGUURYBYTMUEUFYNYGUUNUUQYPMUEUTUHZUKU
    JULUURUUOUEYGYGUUQUUNYRUUNUUQUUTUNUKUOUJUUBUUPUECUUAUDZUNUJZUUMAYMDZAUUADZGUUDYBYTMAUFUVCWMUVDUU
    CMACUGMAUTUHUKUJVBUSUULBUUKDZLUUBUUFLBUUKVAUULUUBUVEUUFUVBUVEBYMDZBUUADZGUUFYBYTMBUFUVFWPUVGUUEM
    BCUGMBUTUHUKUJVBUSVCUUBUUHUUGUUIUUBUUSUUHUUBUUPUUSUVAUUOUURUEYGYGUUNUUQYRUUTUKUOUJUUHUUSUUHUTYJN
    ISZUUSXGYJNUTYSUPUVHUTYINISZUEOUCUUSYIUENUTVDUVIUURUEUVIUTYGNISZUTYHNISZGUURYGYHNUTVEUVJYGUVKUUQ
    YGNUTVFUVKUTYKNISUUQYHYKNUTYQUPUENUTVGUJUKUJUOUJUJUNUJUUIUUGUUIUTWOEIZSZUTWREIZSZHUUGWOWREUTVHUV
    MUUDUVOUUFUVMUTWMEIZSZUTWNEIZSZGUUDWMWNEUTVEUVQWMUVSUUCWMEUTVFAEUTVGUKUJUVOUTWPEIZSZUTWQEIZSZGUU
    FWPWQEUTVEUWAWPUWCUUEWPEUTVFBEUTVGUKUJVIUJUNVBUSVJVKXBXAXCLZLXAXDLXBWSXCLZEIZUAZUWDWNWQLZUWELZEI
    ZUAZXBUWGLZVLUWJAVLFZBVLFZLZWMUWMGZWPUWNGZHZXCLZLZVLUWJSZUWRUWOXCLZLUWTUWRXCUWOGZUXBUWRXCUWMWPLZ
    GZUXDUWOGZHZUXCUWPUXELZUWQUXFLZHUWRUXGLUXHUXIWMUWMWPVMWPUWNUWMVNVOUWPUWQUXEUXFVPVKXCUXDUWOVQVRXC
    UWOLZUXBHZUXBLUXCUXBLUXJUXBVSUXKUXCUXBUXBUXKUXJTUXBTVTTZUXCUXJUXBWAZUXLUXKUXCUXKUXLUXMUNUXCUXKXC
    UWOWBUNUJUJUXBUMVBUSVRUWRUWOXCWCVKUXAUWTUXAVLUWHEIZSZVLUWFSZLUWTUWHUWEEVLWDUXOUWOUXPUWSUXOVLUVRS
    ZVLUWBSZLUWOWNWQEVLWDUXQUWMUXRUWNAEVLVGZBEVLVGZVBUJUXPVLWTSZVLXCEIZSZLUWSWSXCEVLWDUYAUWRUYCXCUYA
    VLUVLSZVLUVNSZHUWRWOWREVLVHUYDUWPUYEUWQUYDVLUVPSZUXQGUWPWMWNEVLVEUYFWMUXQUWMWMEVLVFUXSUKUJUYEVLU
    VTSZUXRGUWQWPWQEVLVEUYGWPUXRUWNWPEVLVFUXTUKUJVIUJXCEVLVFVBUJVBUJUNUSWEUXNUWFWFZUXNUAZUWGLZLUWKUW
    LLUXNUWFWGUYHUWKUYJUWLUYHRUXNSZRUWFSZLZRIUAZUWKRUXNUWFWHUYNARFZBRFZLZWMUYOGZWPUYPGZHZXCLZLZRIUAZ
    UWKUYMVUBRUYKUYQUYLVUAUYKRUVRSZRUWBSZLUYQWNWQERWDVUDUYOVUEUYPAERVGZBERVGZVBUJUYLRWTSZRUYBSZLVUAW
    SXCERWDVUHUYTVUIXCVUHRUVLSZRUVNSZHUYTWOWRERVHVUJUYRVUKUYSVUJRUVPSZVUDGUYRWMWNERVEVULWMVUDUYOWMER
    VFVUFUKUJVUKRUVTSZVUEGUYSWPWQERVEVUMWPVUEUYPWPERVFVUGUKUJVIUJZXCERVFVBUJZVBZURUWKVUCUWIVUBERRUWJ
    SUYMVUBUWHUWEERWDVUPUJWIUNUJUJUYIXBUWGUWGXBUYIABEWJUNUWGUMVBVBUSVKUWGUWDVUHXCLZRIUAZUWDGUWGUWDGX
    CRWTWKVURUWGUWDUWDVURVUARIUAZUWGVUQVUARVUHUYTXCXCVUNXCUMVBURUWGVUSUWEVUAERVUOWIUNUJUWDUMUKUSWLVR
    XBXAXCWCVKVK $.
$}

$( ==== Part 7. *13, *14 and *20: definitions and theorems, by scripts/pm_mm/ramified_star13_20.py 0.1.0. The formula of
   the print stands in the comment of each numbered proposition; it was compared, sign by sign and with its dots, with
   the transcription of the 1910 print (Project Gutenberg #78050), and Lean accepts the statement below it as that of the
   theorem of that name (scripts/pm_mm/ramified_sound.py). The proofs were expanded by a program from outlines written
   for these files. They do not follow the steps PM prints. The rules and lemmas without a number are not PM's. $)

$( ---- From PM's text: the definitions *14.01, *14.02, *14.03, *20.01 and *20.02, as judgments. A description or a class
   has no meaning alone (pp. 69-71 and 75): PM defines propositions in which one stands, and each sign here writes out such a
   proposition, with its scope. *14.04, *20.07 and the identity of classes have no sign here: the comments below say
   where one is written out, and docs/PM_RAMIFIED.md what is left out. $)
$c desc descex desc2 cls e. $.
$( ( desc ph ps ) is [(ix)(ph x)] . ps(ix)(ph x), the description having that proposition for its scope. $)
wdesc $a wff ( desc ph ps ) $.
$( ( descex ph ) is E!(ix)(ph x). $)
wdescex $a wff ( descex ph ) $.
$( ( desc2 ph ps ph2 ) is [(ix)(ph x), (ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)}, f(x, y) being ( ( ph2 x ) y ). $)
wdesc2 $a wff ( desc2 ph ps ph2 ) $.
$( ( cls ph' ps ) is f{z^(ps z)}, f(ph!z^) being ( ph' ph! ), the class having that proposition for its scope. $)
wcls $a wff ( cls ph' ps ) $.
$( ( x e. ph! ) is x e. (ph!z^). $)
wmem $a wff ( x e. ph! ) $.
$( df-desc: PM *14.01, Vol. I (1910) p. 184: [(ix)(ph x)] . ps(ix)(ph x) . = : (Eb) : ph x . <->_x . x = b : ps b Df. $)
${ $d ph vb $. $d ps vb $. $d vb x $.
  df-desc $a |- [ ( desc ph ps ) =Df ( ex ( \ vb . ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( ps vb ) ) ) ) ] $. $}
$( df-descex: PM *14.02, Vol. I (1910) p. 184: E!(ix)(ph x) . = : (Eb) : ph x . <->_x . x = b Df. $)
${ $d ph vb $. $d vb x $.
  df-descex $a |- [ ( descex ph ) =Df ( ex ( \ vb . ( fiff ph ( \ x . ( x = vb ) ) ) ) ) ] $. $}
$( df-desc2: PM *14.03, Vol. I (1910) p. 184: [(ix)(ph x), (ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)} . = :
   [(ix)(ph x)] : [(ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)} Df. $)
${ $d ph2 x $. $d ps x $.
  df-desc2 $a |- [ ( desc2 ph ps ph2 ) =Df ( desc ph ( \ x . ( desc ps ( ph2 x ) ) ) ) ] $. $}
$( df-cls: PM *20.01, Vol. I (1910) p. 199: f{z^(ps z)} . = : (E ph) : ph!x . <->_x . ps x : f(ph!z^) Df. $)
${ $d ph! ph' $. $d ph! ps $.
  df-cls $a |- [ ( cls ph' ps ) =Df ( ex ( \ ph! . ( ( fiff ( \ x . ( ph! x ) ) ps ) /\ ( ph' ph! ) ) ) ) ] $. $}
$( df-mem: PM *20.02, Vol. I (1910) p. 199: x e. (ph!z^) . = . ph!x Df. $)
df-mem $a |- [ ( x e. ph! ) =Df ( ph! x ) ] $.

$( ded-a: an asserted formula under a hypothesis (*2.02). $)
${
  ded-a.1 $e |- p $.
  ded-a $p |- ( h -> p ) $=
    ( wi t2_02 ax-mp )
    ABADCBAEF $.
$}

$( ded-mp: detachment under a hypothesis (*2.77). $)
${
  ded-mp.1 $e |- ( h -> ( p -> q ) ) $.
  ded-mp.2 $e |- ( h -> p ) $.
  ded-mp $p |- ( h -> q ) $=
    ( wi t2_77 ax-mp )
    CAFZCBFZECABFFIJFDCABGHH $.
$}

$( ded-iff: from p <-> q and p, q, under a hypothesis. $)
${
  ded-iff.1 $e |- ( h -> ( p <-> q ) ) $.
  ded-iff.2 $e |- ( h -> p ) $.
  ded-iff $p |- ( h -> q ) $=
    ( wb wi wa t3_26 wn wo df-and cv-sym df-iff cv-trans cv-refl cv-imp cv-mp qsyl ded-mp )
    ABCCABFZABGZDUBBAGZHZUBGUAUBGUBUCIUDUAUBUBUDUBJUCJKJZUAUBUCLZUEUDUAUDUEUFMUAUDABNMOOUBPQRSET $.
$}

$( ded-iffr: from p <-> q and q, p, under a hypothesis. $)
${
  ded-iffr.1 $e |- ( h -> ( p <-> q ) ) $.
  ded-iffr.2 $e |- ( h -> q ) $.
  ded-iffr $p |- ( h -> p ) $=
    ( wb wi wa t3_27 wn wo df-and cv-sym df-iff cv-trans cv-refl cv-imp cv-mp qsyl ded-mp )
    BACCABFZBAGZDABGZUBHZUBGUAUBGUCUBIUDUAUBUBUDUCJUBJKJZUAUCUBLZUEUDUAUDUEUFMUAUDABNMOOUBPQRSET $.
$}

$( ded-iffi: an equivalence from its two halves, under a hypothesis. $)
${
  ded-iffi.1 $e |- ( h -> ( p -> q ) ) $.
  ded-iffi.2 $e |- ( h -> ( q -> p ) ) $.
  ded-iffi $p |- ( h -> ( p <-> q ) ) $=
    ( wi wa wb qcomp cv-refl wn wo df-and cv-sym df-iff cv-trans cv-imp cv-mp )
    CABFZBAFZGZFCABHZFCSTDEICCUAUBCJUASKTKLKZUBSTMZUCUAUBUAUCUDNUBUAABONPPQR $.
$}

$( ded-cases: q from p and from -. p, under a hypothesis (*2.61). $)
${
  ded-cases.1 $e |- ( h -> ( p -> q ) ) $.
  ded-cases.2 $e |- ( h -> ( -. p -> q ) ) $.
  ded-cases $p |- ( h -> q ) $=
    ( wn wi t2_61 qsyl ded-mp )
    AFBGZBCCABGKBGDABHIEJ $.
$}

$( ded-ex: the use of (Ex) . ph x: q, proved from ph y for a y not in h or q (*10.11.21.23). $)
${
  $d h y $.
  $d ph x $.
  $d ph y $.
  $d q x $.
  $d q y $.
  $d x y $.
  ded-ex.1 $e |- ( h -> ( ex ph ) ) $.
  ded-ex.2 $e |- ( ( h /\ ( ph y ) ) -> q ) $.
  ded-ex $p |- ( h -> q ) $=
    ( wex v.x wap wi tlam wall wa t3_3 ax-mp cv-refl bt-imp0 cv-bap0 cv-bvac0 cv-imp cv-trans
    cv-sym cv-mp q10_11_21 q10_23 qiffMp qsyl ded-mp )
    DGZABBHDIZAJHKZLZUIAJZBCUKBCDIZAJZJZBCUKIZJBUNMAJUPFBUNANOBBUOUQBPUQUOUQCUJHKIZCAHKIZJUOUJAHCQUR
    UNUSAHCDRAHCSTUAUBTUCUDULUMAHDUEUFUGEUH $.
$}

$( ded-ex-p1: the same for a predicative function. $)
${
  $d h y! $.
  $d ph' x! $.
  $d ph' y! $.
  $d q x! $.
  $d q y! $.
  $d x! y! $.
  ded-ex-p1.1 $e |- ( h -> ( ex ph' ) ) $.
  ded-ex-p1.2 $e |- ( ( h /\ ( ph' y! ) ) -> q ) $.
  ded-ex-p1 $p |- ( h -> q ) $=
    ( wex-p1 v.x_p wap-p1 wi tlam-p1 wall-p1 wa t3_3 ax-mp cv-refl bt-imp1 cv-bap1 cv-bvac1
    cv-imp cv-trans cv-sym cv-mp q10_11_21-p1 q10_23-p1 qiffMp qsyl ded-mp )
    DGZABBHDIZAJHKZLZUIAJZBCUKBCDIZAJZJZBCUKIZJBUNMAJUPFBUNANOBBUOUQBPUQUOUQCUJHKIZCAHKIZJUOUJAHCQUR
    UNUSAHCDRAHCSTUAUBTUCUDULUMAHDUEUFUGEUH $.
$}

$( some-p1: *10.24 at predicative functions of an individual. $)
${
  $d ph' x! $.
  some-p1 $p |- ( ( ph' y! ) -> ( ex ph' ) ) $=
    ( wap-p1 v.x_p wn tlam-p1 wall-p1 wi wex-p1 ax-10.1-p1 cv-refl cv-bneg1 cv-bap1 cv-neg
    cv-trans cv-imp cv-mp t2_03 ax-mp df-ex-p1 cv-sym )
    ABCZDBCZEDFZGZEZHZUBBIZHUEUBEZHZUGUEAUDCZHUJAUDJUEUEUKUIUEKUKAUCDFCZEUIUCDALULUBDABMNOPQUEUBRSUB
    UBUFUHUBKUHUFDBTUAPQ $.
$}

$( fiff-at: *10.1 at ph x . <->_x . ps x. $)
${
  $d ph x $.
  $d ps x $.
  fiff-at $p |- ( ( fiff ph ps ) -> ( ( ph y ) <-> ( ps y ) ) ) $=
    ( v.x wap wb tlam wall wi wfiff ax-10.1 df-fiff cv-sym bt-iff0 cv-bap0 cv-iff cv-trans
    cv-imp cv-mp )
    DBEZDCEZFDGZHZAUBEZIBCJZABEZACEZFZIAUBKUCUEUDUHUEUCDBCLMUDATDGEZAUADGEZFUHTUADANUIUFUJUGDABODACO
    PQRS $.
$}

$( ded-fiff: *10.11.21 at ph x . <->_x . ps x. $)
${
  $d h y $.
  $d ph x $.
  $d ph y $.
  $d ps x $.
  $d ps y $.
  $d x y $.
  ded-fiff.1 $e |- ( h -> ( ( ph y ) <-> ( ps y ) ) ) $.
  ded-fiff $p |- ( h -> ( fiff ph ps ) ) $=
    ( v.x wap wb tlam wall wi wfiff cv-refl bt-iff0 cv-bap0 cv-iff cv-trans cv-sym cv-imp cv-mp
    q10_11_21 df-fiff )
    AFCGZFDGZHFIZJZKACDLZKABUEABCGZBDGZHZKABUEGZKEAAUJUKAMZUKUJUKBUCFIGZBUDFIGZHUJUCUDFBNUMUHUNUIFBC
    OFBDOPQRSTUAAAUFUGULUGUFFCDUBRST $.
$}

$( fiff2-at: *11.1 at ph(x, y) . <->_{x,y} . ps(x, y). $)
${
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  $d y z $.
  fiff2-at $p |- ( ( fiff2 ph2 ps2 ) -> ( ( ( ph2 z ) w ) <-> ( ( ps2 z ) w ) ) ) $=
    ( v.x v.y tap2 wap wb tlam tlam2 wall2 wi wfiff2 q11_1 v.u v.v wall df-all2 v.t cv-ball00
    cv-bl2 cv-red0 bt-iff0 cv-bap2a cv-iff cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym df-fiff2
    cv-imp cv-mp )
    EFECGZHZFEDGZHZIZFJKZLZBAUTGHZMCDNZBACGZHZBADGZHZIZMABUTOVAVCVBVHVAPQUTGHZPJRZQJZRZVCQPUTSVLQPQC
    GZHZPQDGZHZIZPJKZLZVCVLFEVRGHZFJRZEJZRZVSVLFTCGZHZFTDGZHZIZFJZRZTJRZWCVLPWDHZPWFHZIZPJRZTJRWKVJW
    OQTTVKHTVIQJHZPJRWOVIQTPUAWPWNPWPTPQUSEJZHZFJHZQJHZWNVIWSQTUSEFQPUBUCWTTVQQJZHZWNWSVQQTWSPFVMHZF
    VOHZIZFJHZVQWRXEFPWRQUPEJZHZQUREJZHZIXEUPUREQUDXHXCXJXDEFQCUEEFQDUEUFUGUCXFPXCFJHZPXDFJHZIVQXCXD
    FPUDXKVNXLVPFPVMUHFPVOUHUFUGUGUCXBTVNQJZHZTVPQJZHZIWNVNVPQTUDXNWLXPWMQPTCUEQPTDUEUFUGUGUGUIUGUJW
    OWJTWJWOWHWNFPPWIHPWEFJHZPWGFJHZIWNWEWGFPUDXQWLXRWMFPWDUHFPWFUHUFUGUJUKUIUGWCWKWAWJETTWBHTVTEJHZ
    FJRWJVTETFUAXSWHFXSTFEXAHZPJHZEJHZWHVTYAETVQQPEFUBUCYBTWQHZWHYAUSETYAFPUOHZPUQHZIZPJHZUSXTYFPFXT
    EXMHZEXOHZIYFVNVPQEUDYHYDYIYEQPECUEQPEDUEUFUGUCYGFYDPJHZFYEPJHZIUSYDYEPFUDYJUPYKURPFUOUHPFUQUHUF
    UGUGUCYCTXGHZTXIHZIWHUPURETUDYLWEYMWGEFTCUEEFTDUEUFUGUGUGUIUGUJUKUGVSWCEFVRSUKUGVCVSQPCDULUKUGUG
    VBBAWQHZFJHZVHUSEFABUBYOBFVDHZFVFHZIZFJHZVHYNYRFBYNAXGHZAXIHZIYRUPUREAUDYTYPUUAYQEFACUEEFADUEUFU
    GUCYSBYPFJHZBYQFJHZIVHYPYQFBUDUUBVEUUCVGFBVDUHFBVFUHUFUGUGUGUMUN $.
$}

$( fimp2-at: *11.1 at ph(x, y) . ->_{x,y} . ps(x, y). $)
${
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps2 t $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 x $.
  $d ps2 y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  $d y z $.
  fimp2-at $p |- ( ( fimp2 ph2 ps2 ) -> ( ( ( ph2 z ) w ) -> ( ( ps2 z ) w ) ) ) $=
    ( v.x v.y tap2 wap wi tlam tlam2 wall2 wfimp2 q11_1 v.u v.v wall df-all2 v.t cv-ball00
    cv-bl2 cv-red0 bt-imp0 cv-bap2a cv-imp cv-trans cv-bap0 cv-all0 cv-cbv0 cv-sym df-fimp2
    cv-mp )
    EFECGZHZFEDGZHZIZFJKZLZBAURGHZICDMZBACGZHZBADGZHZIZIABURNUSVAUTVFUSOPURGHZOJQZPJZQZVAPOURRVJPOPC
    GZHZOPDGZHZIZOJKZLZVAVJFEVPGHZFJQZEJZQZVQVJFSCGZHZFSDGZHZIZFJZQZSJQZWAVJOWBHZOWDHZIZOJQZSJQWIVHW
    MPSSVIHSVGPJHZOJQWMVGPSOTWNWLOWNSOPUQEJZHZFJHZPJHZWLVGWQPSUQEFPOUAUBWRSVOPJZHZWLWQVOPSWQOFVKHZFV
    MHZIZFJHZVOWPXCFOWPPUNEJZHZPUPEJZHZIXCUNUPEPUCXFXAXHXBEFPCUDEFPDUDUEUFUBXDOXAFJHZOXBFJHZIVOXAXBF
    OUCXIVLXJVNFOVKUGFOVMUGUEUFUFUBWTSVLPJZHZSVNPJZHZIWLVLVNPSUCXLWJXNWKPOSCUDPOSDUDUEUFUFUFUHUFUIWM
    WHSWHWMWFWLFOOWGHOWCFJHZOWEFJHZIWLWCWEFOUCXOWJXPWKFOWBUGFOWDUGUEUFUIUJUHUFWAWIVSWHESSVTHSVREJHZF
    JQWHVRESFTXQWFFXQSFEWSHZOJHZEJHZWFVRXSESVOPOEFUAUBXTSWOHZWFXSUQESXSFOUMHZOUOHZIZOJHZUQXRYDOFXREX
    KHZEXMHZIYDVLVNPEUCYFYBYGYCPOECUDPOEDUDUEUFUBYEFYBOJHZFYCOJHZIUQYBYCOFUCYHUNYIUPOFUMUGOFUOUGUEUF
    UFUBYASXEHZSXGHZIWFUNUPESUCYJWCYKWEEFSCUDEFSDUDUEUFUFUFUHUFUIUJUFVQWAEFVPRUJUFVAVQPOCDUKUJUFUFUT
    BAWOHZFJHZVFUQEFABUAYMBFVBHZFVDHZIZFJHZVFYLYPFBYLAXEHZAXGHZIYPUNUPEAUCYRYNYSYOEFACUDEFADUDUEUFUB
    YQBYNFJHZBYOFJHZIVFYNYOFBUCYTVCUUAVEFBVBUGFBVDUGUEUFUFUFUEUL $.
$}

$( ded-fiff2: *11.11.3 at ph(x, y) . <->_{x,y} . ps(x, y). $)
${
  $d h w $.
  $d h z $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 w $.
  $d ps2 x $.
  $d ps2 y $.
  $d ps2 z $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  ded-fiff2.1 $e |- ( h -> ( ( ( ph2 z ) w ) <-> ( ( ps2 z ) w ) ) ) $.
  ded-fiff2 $p |- ( h -> ( fiff2 ph2 ps2 ) ) $=
    ( v.y v.x tap2 wap wb tlam wall wi wfiff2 cv-refl bt-iff0 cv-bap0 cv-iff cv-trans cv-sym
    cv-imp cv-mp q10_11_21 cv-ball00 cv-bap2a cv-all0 tlam2 wall2 v.u v.v cv-cbv0 cv-red0
    cv-bl2 df-all2 df-fiff2 )
    AGHDIJZGHEIJZKZGLZMZHLZMZNADEOZNABVBAGBDIZJZGBEIZJZKZGLZMZNABVBJZNACVJACVEJZCVGJZKZNACVJJZNFAAVO
    VPAPZVPVOVPCVFGLJZCVHGLJZKVOVFVHGCQVRVMVSVNGCVERGCVGRSTUAUBUCUDAAVKVLVQVLVKVLBUSHLZJZGLMVKUSHBGU
    EWAVIGWABUQHLZJZBURHLZJZKVIUQURHBQWCVFWEVHHGBDUFHGBEUFSTUGTUAUBUCUDAAVCVDVQVCHUTUHZUIZVDVCUJUKWF
    IJZUJLMZUKLMZWGVCGUKDIZJZGUKEIZJZKZGLZMZUKLMWJVAWQHUKUKVBJUKVTJZGLZMWQUSHUKGUEWRWOGWRUKWBJZUKWDJ
    ZKWOUQURHUKQWTWLXAWNHGUKDUFHGUKEUFSTZUGTULWQWIUKWQUJWKJZUJWMJZKZUJLMWIWOXEGUJUJWPJZUJWLGLJZUJWNG
    LJZKXEWLWNGUJQXGXCXHXDGUJWKRGUJWMRSTZULXEWHUJXEUJWSJZWHXJXEXJXFXEWRWOGUJXBUMXITUAWHXJUSHGUKUJUNU
    ATUGTUGTWGWJUKUJWFUOUATVDWGHGDEUPUATUBUC $.
$}

$( ded-fimp2: *11.11.3 at ph(x, y) . ->_{x,y} . ps(x, y). $)
${
  $d h w $.
  $d h z $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d ps2 u $.
  $d ps2 v $.
  $d ps2 w $.
  $d ps2 x $.
  $d ps2 y $.
  $d ps2 z $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  ded-fimp2.1 $e |- ( h -> ( ( ( ph2 z ) w ) -> ( ( ps2 z ) w ) ) ) $.
  ded-fimp2 $p |- ( h -> ( fimp2 ph2 ps2 ) ) $=
    ( v.y v.x tap2 wap wi tlam wall wfimp2 cv-refl bt-imp0 cv-bap0 cv-imp cv-trans cv-sym cv-mp
    q10_11_21 cv-ball00 cv-bap2a cv-all0 tlam2 wall2 v.u v.v cv-cbv0 cv-red0 cv-bl2 df-all2
    df-fimp2 )
    AGHDIJZGHEIJZKZGLZMZHLZMZKADENZKABUTAGBDIZJZGBEIZJZKZGLZMZKABUTJZKACVHACVCJZCVEJZKZKACVHJZKFAAVM
    VNAOZVNVMVNCVDGLJZCVFGLJZKVMVDVFGCPVPVKVQVLGCVCQGCVEQRSTRUAUBAAVIVJVOVJVIVJBUQHLZJZGLMVIUQHBGUCV
    SVGGVSBUOHLZJZBUPHLZJZKVGUOUPHBPWAVDWCVFHGBDUDHGBEUDRSUESTRUAUBAAVAVBVOVAHURUFZUGZVBVAUHUIWDIJZU
    HLMZUILMZWEVAGUIDIZJZGUIEIZJZKZGLZMZUILMWHUSWOHUIUIUTJUIVRJZGLZMWOUQHUIGUCWPWMGWPUIVTJZUIWBJZKWM
    UOUPHUIPWRWJWSWLHGUIDUDHGUIEUDRSZUESUJWOWGUIWOUHWIJZUHWKJZKZUHLMWGWMXCGUHUHWNJZUHWJGLJZUHWLGLJZK
    XCWJWLGUHPXEXAXFXBGUHWIQGUHWKQRSZUJXCWFUHXCUHWQJZWFXHXCXHXDXCWPWMGUHWTUKXGSTWFXHUQHGUIUHULTSUESU
    ESWEWHUIUHWDUMTSVBWEHGDEUNTSRUA $.
$}

$( ident-at: x = y at one predicative function: *10.1 with *13.01. $)
${
  ident-at $p |- ( ( x = y ) -> ( ( g! x ) -> ( g! y ) ) ) $=
    ( v.f_p wapp1 wi tlam-p1 wall-p1 wap-p1 wident ax-10.1-p1 df-ident cv-sym bt-imp1 cv-bapp1
    cv-imp cv-trans cv-mp )
    ADEZBDEZFDGZHZCUAIZFABJZACEZBCEZFZFCUAKUBUDUCUGUDUBABDLMUCCSDGIZCTDGIZFUGSTDCNUHUEUIUFADCOBDCOPQ
    PR $.
$}

$( bt-ident-l: beta into x = z, derived. $)
${
  $d ph! x $.
  $d x z $.
  bt-ident-l $p |- [ ( ( \ x . ( x = z ) ) y ) =Df ( y = z ) ] $=
    ( wident tlam wap v.ph_p wapp1 wi tlam-p1 wall-p1 df-ident cv-red0 cv-ball01 bt-imp0
    cv-bapp0 cv-bvac0 cv-imp cv-trans cv-all1 cv-sym )
    BACDZAEFZBGHZCGHZIZGJKZBCDZUCBAGHZUEIZGJKZAEFZUGUBUKABACGLMULBUJAEFZGJKUGUJABGNUMUFGUMBUIAEFZBUE
    AEFZIUFUIUEABOUNUDUOUEABGPUEABQRSTSSUHUGBCGLUAS $.
$}

$( bt-ident-r: beta into z = x, derived. $)
${
  $d ph! x $.
  $d x z $.
  bt-ident-r $p |- [ ( ( \ x . ( z = x ) ) y ) =Df ( z = y ) ] $=
    ( wident tlam wap v.ph_p wapp1 wi tlam-p1 wall-p1 df-ident cv-red0 cv-ball01 bt-imp0
    cv-bvac0 cv-bapp0 cv-imp cv-trans cv-all1 cv-sym )
    BCADZAEFZCGHZBGHZIZGJKZCBDZUCBUDAGHZIZGJKZAEFZUGUBUKABCAGLMULBUJAEFZGJKUGUJABGNUMUFGUMBUDAEFZBUI
    AEFZIUFUDUIABOUNUDUOUEUDABPABGQRSTSSUHUGCBGLUAS $.
$}

$( q13_15: PM *13.15, Vol. I (1910) p. 178: |- . x = x. $)
${
  $d g! p $.
  $d g! w! $.
  $d g! x $.
  q13_15 $p |- ( x = x ) $=
    ( v.w_p wapp1 wi tlam-p1 wall-p1 wident w.p t2_08 v.g_p wap-p1 wa t3_27 t3_3 ax-mp cv-refl
    bt-imp1 cv-bapp1 cv-imp cv-trans cv-sym cv-mp q10_11_21-p1 df-ident )
    ABCZUEDBEZFZAAGZHHDZUGHIUIJUFUIAJCZUJDZDZUIJUFKZDUIUJLUJDULUIUJMUIUJUJNOUIUIUKUMUIPUMUKUMJUEBEKZ
    UNDUKUEUEBJQUNUJUNUJABJRZUOSTUASUBUCOUHUGAABUDUAUB $.
$}

$( q13_16: PM *13.16, Vol. I (1910) p. 178: |- : x = y . <-> . y = x. $)
${
  $d t x $.
  $d t y $.
  q13_16 $p |- ( ( x = y ) <-> ( y = x ) ) $=
    ( wident wi v.t tlam wap q13_101 cv-refl bt-ident-l cv-imp cv-mp ded-a t2_08 ded-mp q13_15
    qiffI )
    ABCZBACZAACZSRRTSDZRRUADZRRAEACEFZGZBUCGZDZDUBABUCHRRUFUARIUDTUESEAAJEBAJKKLMRNOTRAPMOBBCZRSSUGR
    DZSSUHDZSSBEBCEFZGZAUJGZDZDUIBAUJHSSUMUHSIUKUGULREBBJEABJKKLMSNOUGSBPMOQ $.
$}

$( q13_17: PM *13.17, Vol. I (1910) p. 178: |- : x = y . y = z . -> . x = z. $)
${
  $d g! w! $.
  $d g! x $.
  $d g! y $.
  $d g! z $.
  q13_17 $p |- ( ( ( x = y ) /\ ( y = z ) ) -> ( x = z ) ) $=
    ( wident wa v.w_p wapp1 wi tlam-p1 wall-p1 v.g_p wap-p1 t3_26 t2_08 qsyl t3_27 ident-at
    ded-mp t3_3 ax-mp cv-refl bt-imp1 cv-bapp1 cv-imp cv-trans cv-sym cv-mp q10_11_21-p1
    df-ident )
    ABDZBCDZEZAFGZCFGZHFIZJZHULACDZHULKUOULAKGZCKGZHZHZULKUOLZHULUREZUSHVABKGZUSVCVCUKVDUSHVCULUKVCU
    LULULURMULNOZUJUKPOBCKQOURVDVCVCUJURVDHVCULUJVEUJUKMOABKQOULURPRRULURUSSTULULUTVBULUAZVBUTVBKUMF
    ILZKUNFILZHUTUMUNFKUBVGURVHUSAFKUCCFKUCUDUEUFUDUGUHULULUPUQVFUQUPACFUIUFUDUG $.
$}

$( q13_11: PM *13.11, Vol. I (1910) p. 177: |- :. x = y . <-> : ph!x . <->_ph . ph!y. $)
${
  $d g! ph! $.
  $d g! w! $.
  $d g! x $.
  $d g! y $.
  $d ph! w! $.
  $d w! x $.
  $d w! y $.
  q13_11 $p |- ( ( x = y ) <-> ( fiff ( \ ph! . ( ph! x ) ) ( \ ph! . ( ph! y ) ) ) ) $=
    ( wident wapp1 tlam-p1 wfiff-p1 v.w_p wb wall-p1 wi v.g_p wap-p1 wa t3_26 t2_08 qsyl
    ident-at t3_27 ded-mp t3_3 ax-mp q13_16 ded-a ded-iff ded-iffi cv-refl bt-iff1 cv-bapp1
    cv-iff cv-trans cv-sym cv-imp cv-mp q10_11_21-p1 cv-all1 df-fiff-p1 ax-10.1-p1 bt-imp1
    df-ident qiffI )
    ABDZACECFZBCECFZGZVBAHEZBHEZIZHFZJZKVBVEKVBLVIVBALEZBLEZIZKVBLVIMZKVKVLVBVBVKNZVLKVBVKVLKZKVKVLV
    OVOVBVPVOVBVBVBVKOVBPZQABLRQVBVKSTVBVKVLUAUBVBVLNZVKKVBVLVKKZKVLVKVRVRBADZVSVBVTVRVBVTIVRABUCUDV
    RVBVBVBVLOVQQUEBALRQVBVLSTVBVLVKUAUBUFVBVBVMVNVBUGZVNVMVNLVFHFMZLVGHFMZIVMVFVGHLUHWBVKWCVLAHLUIZ
    BHLUIZUJUKZULUMUNUOVBVBVJVEWAVJHVCMZHVDMZIZHFJZVEVHWIHVFWGVGWHWGVFACHUIZULWHVGBCHUIZULUJUPVEWJHV
    CVDUQZULUKUMUNVEVFVGKHFZJZKVEVBKVELWNVEVPKZVELWNMZKVEVKNZVLKWPVKVLWRWRVJVMWRVEKWRVJKWRVEVEVEVKOV
    EPQWRWRVEVJWRUGVEWJVJWMWIVHHWGVFWHVGWKWLUJUPUKUMUNVJVNKVJVMKLVIURVJVJVNVMVJUGWFUMUNQVEVKSUEVEVKV
    LUAUBVEVEVPWQVEUGZWQVPWQWBWCKVPVFVGHLUSWBVKWCVLWDWEUMUKULUMUNUOVEVEWOVBWSVBWOABHUTULUMUNVA $.
$}

$( q13_12: PM *13.12, Vol. I (1910) p. 178: |- : x = y . -> . ps x <-> ps y. $)
${
  q13_12 $p |- ( ( x = y ) -> ( ( ps x ) <-> ( ps y ) ) ) $=
    ( wap wident wa wi q13_101 ded-a t3_26 t2_08 qsyl ded-mp t3_27 t3_3 ax-mp wb q13_16 ded-iff
    ded-iffi )
    ACDZBCDZABEZUCUAFZUBGUCUAUBGZGZUAUBUDUCUEUDUFUDABCHIUDUCUCUCUAJUCKZLMUCUANMUCUAUBOPUCUBFZUAGUCUB
    UAGZGUBUAUHBAEZUIUHUJUIGUHBACHIUCUJUHUCUJQUHABRIUHUCUCUCUBJUGLSMUCUBNMUCUBUAOPT $.
$}

$( q13_183: PM *13.183, Vol. I (1910) p. 178: |- :. x = y . <-> : z = x . <->_z . z = y. $)
${
  $d i m $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d m x $.
  $d m y $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d x z $.
  $d y z $.
  q13_183 $p |- ( ( x = y ) <-> ( fiff ( \ z . ( z = x ) ) ( \ z . ( z = y ) ) ) ) $=
    ( wident tlam wfiff v.i wi v.m wb wap wa t3_27 t3_26 t2_08 qsyl qcomp q13_17 t3_3 ax-mp
    q13_16 ded-a ded-iff ded-iffi cv-refl bt-ident-l cv-sym cv-iff cv-imp cv-mp ded-fiff v.v
    wall df-fiff cv-trans cv-all0 fiff-at q13_15 qiffI )
    ABDZCADCEZCBDCEZFZUTGADGEZGBDGEZFZHUTVCHUTIVDVEUTIADZIBDZJZHUTIVDKZIVEKZJZHVGVHUTUTVGLZVHHUTVGVH
    HHVMVGUTLVHVMVGUTUTVGMVMUTUTUTVGNUTOZPQIABRPUTVGVHSTUTVHLZVGHUTVHVGHHVOVHBADZLVGVOVHVPUTVHMUTVPV
    OUTVPJVOABUAUBVOUTUTUTVHNVNPUCQIBARPUTVHVGSTUDUTUTVIVLUTUEZVGVJVHVKVJVGGIAUFUGVKVHGIBUFUGUHUIUJU
    KUTUTVFVCVQVFULVDKZULVEKZJZULEUMZVCULVDVEUNWAULVAKZULVBKZJZULEUMZVCVTWDULVRWBVSWCVRULADZWBGULAUF
    WBWFCULAUFUGUOVSULBDZWCGULBUFWCWGCULBUFUGUOUHUPVCWEULVAVBUNUGUOUOUIUJAADZUTVCVCVCWHUTJZVCOVCAVAK
    ZAVBKZJZHVCWIHAVAVBUQVCVCWLWIVCUEWJWHWKUTCAAUFCABUFUHUIUJPWHVCAURUBUCUS $.
$}

$( q13_191: PM *13.191, Vol. I (1910) p. 178: |- :. y = x . ->_y . ph y : <-> . ph x. $)
${
  $d i m $.
  $d i ph $.
  $d i x $.
  $d i y $.
  $d m ph $.
  $d m x $.
  $d x y $.
  q13_191 $p |- ( ( fimp ( \ y . ( y = x ) ) ph ) <-> ( ph x ) ) $=
    ( wident tlam wfimp wap v.i wi wall t2_08 cv-refl df-fimp bt-ident-l cv-imp cv-all0
    cv-trans cv-mp ax-10.1 bt-imp0 cv-bap0 qsyl q13_15 ded-a ded-mp v.m wa q13_101 wb q13_16
    t3_27 ded-iff t3_26 t3_3 ax-mp cv-sym q10_11_21 qiffI )
    BADBEZCFZACGZAADZVAUTUTHADZHCGZIZHEZJZVBVAIZUTUTIUTVGIUTKUTUTUTVGUTLUTHUSGZVDIZHEJZVGHUSCMZVJVEH
    VIVCVDVDBHANZVDLZOPQORVGAVFGZIVGVHIAVFSVGVGVOVHVGLVOAVCHEZGZAVDHEZGZIVHVCVDHATVQVBVSVAHAANHACUAO
    QORUBVBUTAUCUDUEVAVGIVAUTIVAUFVFVAUFADZUFCGZIZIZVAUFVFGZIVAVTUGZWAIWCVAWAWEAUFDZVAWAIZWEWFWGIWEA
    UFCUHUDVTWFWEVTWFUIWEUFAUJUDVAVTUKULUEWEVAVAVAVTUMVAKUBUEVAVTWAUNUOVAVAWBWDVALZWDWBWDUFVPGZUFVRG
    ZIWBVCVDHUFTWIVTWJWAHUFANHUFCUAOQUPORUQVAVAVGUTWHVGVKUTVEVJHVCVIVDVDVIVCVMUPVNOPUTVKVLUPQORUR $.
$}

$( q13_192: PM *13.192, Vol. I (1910) p. 179: |- :. (Ec) : x = b . <->_x . x = c : ps c : <-> . ps b. PM's b and c are the variables vb and vc, since b and c are formula variables in the file. $)
${
  $d i n $.
  $d i v $.
  $d i vb $.
  $d m ps $.
  $d m v $.
  $d m vb $.
  $d m vc $.
  $d m x $.
  $d n ps $.
  $d n vb $.
  $d ps vc $.
  $d v vb $.
  $d v vc $.
  $d v x $.
  $d vb vc $.
  $d vb x $.
  $d vc x $.
  q13_192 $p |- ( ( ex ( \ vc . ( ( fiff ( \ x . ( x = vb ) ) ( \ x . ( x = vc ) ) ) /\ ( ps vc ) ) ) ) <-> ( ps vb ) ) $=
    ( wident tlam wfiff wap wa wex v.m t2_08 wi q13_101 ded-a wb q13_16 t3_27 t3_26 qsyl
    fiff-at cv-refl bt-ident-l cv-iff cv-imp cv-mp q13_15 ded-iff ded-mp v.v wall df-fiff
    cv-all0 cv-trans cv-and bt-and0 cv-red0 cv-ball00 bt-iff0 cv-bvac0 bt-ident-r cv-bap0
    cv-sym ded-ex v.i v.n t3_3 ax-mp ded-iffi ded-fiff qcomp q9_1 qiffI )
    ACEAFZADEAFZGZDBHZIDFZJZCBHZVTVSKVRVSLVSVNAKEAFZGZKBHZIZIZVTMVSKVRHZIZVTMWCVTWEKCEZWCVTMZWEWHWIM
    WEKCBNOCKEZWHWEWJWHPWECKQOCCEZWJWEWEWBWKWJPZWEWDWBVSWDRZWBWCSTWBCVNHZCWAHZPZMWBWLMCVNWAUAWBWBWPW
    LWBUBWNWKWOWJACCUCACKUCUDUEUFTWKWECUGOUHUHUIWEWDWCWMWBWCRTUIWEWGVTVTVSVSWDWFVSUBZWDUJVNHZUJKEZPZ
    UJFUKZWCIZWFWBXAWCWCWBWRUJWAHZPZUJFUKXAUJVNWAULXDWTUJWRWRXCWSWRUBZAUJKUCUDUMUNWCUBUOWFXBWFKVPDFZ
    HZKVQDFZHZIXBVPVQDKUPXGXAXIWCXGKWRUJVOHZPZUJFUKZDFZHZXAVPXLDKUJVNVOULZUQXNKXKDFZHZUJFUKXAXKDKUJU
    RXQWTUJXQKWRDFZHZKXJDFZHZPWTWRXJDKUSXSWRYAWSWRDKUTYAKUJDEZDFZHWSXJYBDKAUJDUCZUQDKUJVAUNUDUNUMUNU
    NDKBVBUOUNVCUNUOVTUBZUEUFVDVTVNVNGZVTIZVSVTVECEVEFZYHGZVTIZMVTYGMVTYIVTVTVFYHYHVTVFCEZYKPZMVTVFY
    HHZYMPZMYKYKVTVTYKIYKMVTYKYKMMVTYKRVTYKYKVGVHZYOVIVTVTYLYNYEYKYMYKYMYMYKVEVFCUCVCZYPUDUEUFVJVTLV
    KVTVTYJYGYEYIYFVTVTYIUJYHHZYQPZUJFUKZYFUJYHYHULYSWRWRPZUJFUKZYFYRYTUJYQWRYQWRYQUJCEZWRVEUJCUCWRU
    UBAUJCUCVCZUNZUUDUDUMYFUUAUJVNVNULVCZUNUNYEUOUEUFCVRHZVSMYGVSMCVRVLUUFYGVSVSUUFWRUUBPZUJFUKZVTIZ
    YGUUFCXFHZCXHHZIUUIVPVQDCUPUUJUUHUUKVTUUJCXMHZUUHVPXLDCXOUQUULCXPHZUJFUKUUHXKDCUJURUUMUUGUJUUMCX
    RHZCXTHZPUUGWRXJDCUSUUNWRUUOUUBWRDCUTUUOCYCHUUBXJYBDCYDUQDCUJVAUNUDUNUMUNUNDCBVBUOUNUUHYFVTVTUUH
    UUAYFUUGYTUJWRWRUUBWRXEUUCUDUMUUEUNYEUOUNWQUEUFTVM $.
$}

$( q13_195: PM *13.195, Vol. I (1910) p. 179: |- : (Ey) . y = x . ph y . <-> . ph x. $)
${
  $d m ph $.
  $d m x $.
  $d m y $.
  $d ph y $.
  $d x y $.
  q13_195 $p |- ( ( ex ( \ y . ( ( y = x ) /\ ( ph y ) ) ) ) <-> ( ph x ) ) $=
    ( wident wap wa tlam wex v.m t2_08 wi q13_101 ded-a t3_27 t3_26 qsyl ded-mp cv-refl bt-and0
    bt-ident-l cv-bap0 cv-and cv-trans cv-sym cv-imp cv-mp ded-ex q13_15 qcomp q9_1 qiffI )
    BADZBCEZFBGZHZACEZUPUOIUNUOJUOIADZICEZFZFZUPKUOIUNEZFZUPKURUPUTUQURUPKZUTUQVCKUTIACLMUTUSUQUOUSN
    ZUQUROPQUTUSURVDUQURNPQUTVBUPUPUOUOUSVAUORZVAUSVAIULBGZEZIUMBGZEZFUSULUMBISVGUQVIURBIATBICUAUBUC
    UDUBUPRUEUFUGUPAADZUPFZUOUPVJUPVJUPAUHMUPJUIAUNEZUOKVKUOKAUNUJVLVKUOUOVLAVFEZAVHEZFVKULUMBASVMVJ
    VNUPBAATBACUAUBUCVEUEUFPUK $.
$}

$( q13_21: PM *13.21, Vol. I (1910) p. 179: |- :. z = x . w = y . ->_{z,w} . ph(z, w) : <-> . ph(x, y). $)
${
  $d i j $.
  $d i k $.
  $d i m $.
  $d i n $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k m $.
  $d k ph2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d m n $.
  $d m ph2 $.
  $d m t $.
  $d m u $.
  $d m v $.
  $d m w $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph2 $.
  $d n x $.
  $d n y $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x z $.
  $d y z $.
  q13_21 $p |- ( ( fimp2 ( \ z . ( \ w . ( ( z = x ) /\ ( w = y ) ) ) ) ph2 ) <-> ( ( ph2 x ) y ) ) $=
    ( wident wa tlam tlam2 wfimp2 tap2 wap wi t2_08 fimp2-at cv-refl cv-bl2 bt-and0 bt-ident-l
    cv-bvac0 cv-and cv-trans cv-red0 cv-imp cv-mp qsyl q13_15 ded-a qcomp ded-mp v.i v.j v.m
    v.n q13_101 wb q13_16 t3_27 ded-iff v.t cv-bap2a t3_26 t3_3 ax-mp cv-sym ded-fimp2 v.v v.u
    wall2 df-fimp2 v.k wall df-all2 cv-ball00 bt-imp0 cv-bap0 cv-all0 cv-cbv0 qiffI )
    CCAFZDBFZGZDHIZEJZBAEKLZAAFZBBFZGZWEWDWDWDWHWEMZWDNWDBAWCKLZWEMZMWDWIMABWCEOWDWDWKWIWDPWJWHWEWEW
    JBAWBCHZLZDHLZWHWBCDABQWNBWFWAGZDHLZWHWMWODBWMAVTCHZLZAWACHZLZGWOVTWACARWRWFWTWACAASWACATUAUBUCW
    PBWFDHLZBWADHZLZGWHWFWADBRXAWFXCWGWFDBTDBBSUAUBUBUBWEPZUDUDUEUFWDWFWGWFWDAUGUHWGWDBUGUHUIUJWEUKU
    KAFZULBFZGZULHIZEJZMWEWDMWEUMUNXHEWEUMAFZUNBFZGZUNUMEKZLZMZMZWEUNUMXHKLZXNMZMWEXLGZXNMXPBXMLZXNX
    SBUNFZXTXNMZXSYAYBMXSBUNXMUOUHXKYAXSXKYAUPXSUNBUQUHXSXLXKWEXLURZXJXKURUFUSUJWEXTXSAUMFZWEXTMZXSY
    DYEMZXSYDABUTEKZLUTHZLZUMYHLZMZMYFAUMYHUOYDYDYKYEYDPYIWEYJXTUTBAEVAUTBUMEVAUDUDUEUHXJYDXSXJYDUPX
    SUMAUQUHXSXLXJYCXJXKVBUFUSUJXSWEWEWEXLVBWENUFUJUJWEXLXNVCVDWEWEXOXRXDXLXQXNXNXLUNUMXGUKHZLZULHLZ
    XQYNXLYNUNXJXFGZULHLZXLYMYOULUNYMUMXEUKHZLZUMXFUKHZLZGYOXEXFUKUMRYRXJYTXFUKUMASXFUKUMTUAUBUCYPUN
    XJULHLZUNXFULHZLZGXLXJXFULUNRUUAXJUUCXKXJULUNTULUNBSUAUBUBVEXQYNXGUKULUMUNQVEUBXNPUDUDUEVFWEWEXI
    WDXDXIVGVHVGXHKLZVHVGEKZLZMZVHHIZVIZWDVGVHXHEVJUUIVKUTUUHKLZVKHVLZUTHZVLZWDUTVKUUHVMUUMUTVKUTWCK
    LZVKYGLZMZVKHIZVIZWDUUMVHVGUUQKLZVHHVLZVGHZVLZUURUUMXJVHBFZGZVHXMLZMZVHHZVLZUMHVLZUVBUUMXJVKBFZG
    ZVKXMLZMZVKHVLZUMHVLUVIUUKUVNUTUMUMUULLUMUUJUTHLZVKHVLUVNUUJUTUMVKVNUVOUVMVKUVOUMVKUTUUGVGHLZVHH
    LZUTHLZUVMUUJUVQUTUMUUGVGVHUTVKQUCUVRUMUTAFZUVJGZUUOMZUTHLZUVMUVQUWAUTUMUVQVKUVSUVCGZVHYGLZMZVHH
    LZUWAUVPUWEVHVKUVPUTUUDVGHLZUTUUFVGHZLZMUWEUUDUUFVGUTVOUWGUWCUWIUWDUWGUTVHVGYLLZULHLZVGHLZUWCUUD
    UWKVGUTXGUKULVGVHQUCUWLUTVGAFZUVCGZVGHZLZUWCUWKUWNVGUTUWKVHUWMXFGZULHLZUWNUWJUWQULVHUWJVGYQLZVGY
    SLZGUWQXEXFUKVGRUWSUWMUWTXFUKVGASXFUKVGTUAUBUCUWRVHUWMULHLZVHUUBLZGUWNUWMXFULVHRUXAUWMUXBUVCUWMU
    LVHTULVHBSUAUBUBUCUWPUTUWMVGHZLZUTUVCVGHZLZGUWCUWMUVCVGUTRUXDUVSUXFUVCVGUTASUVCVGUTTUAUBUBUBVGVH
    UTEVAUDUBUCUWFVKUWCVHHLZVKUWDVHHLZMUWAUWCUWDVHVKVOUXGUVTUXHUUOUXGVKUVSVHHLZVKUVCVHHLZGUVTUVSUVCV
    HVKRUXIUVSUXJUVJUVSVHVKTVHVKBSZUAUBVHVKYGVPUDUBUBUCUWBUMUVTUTHZLZUMUUOUTHZLZMUVMUVTUUOUTUMVOUXMU
    VKUXOUVLUXMUMUVSUTHZLZUMUVJUTHZLZGUVKUVSUVJUTUMRUXQXJUXSUVJUTUMASUVJUTUMTUAUBUTVKUMEVAUDUBUBUBVQ
    UBVRUVNUVHUMUVHUVNUVFUVMVHVKVKUVGLVKUVDVHHLZVKUVEVHHLZMUVMUVDUVEVHVKVOUXTUVKUYAUVLUXTVKXJVHHLZUX
    JGUVKXJUVCVHVKRUYBXJUXJUVJXJVHVKTUXKUAUBVHVKXMVPUDUBVRVEVQUBUVBUVIUUTUVHVGUMUMUVALUMUUSVGHLZVHHV
    LUVHUUSVGUMVHVNUYCUVFVHUYCUMVHVGUUPUTHLZVKHLZVGHLZUVFUUSUYEVGUMUUPUTVKVGVHQUCUYFUMUWNUUFMZVGHLZU
    VFUYEUYGVGUMUYEVHUWMUVJGZVKUUELZMZVKHLZUYGUYDUYKVKVHUYDVGUUNUTHLZVGUXNLZMUYKUUNUUOUTVGVOUYMUYIUY
    NUYJUYMVGVKUTWLLZDHLZUTHLZUYIUUNUYPUTVGWBCDUTVKQUCUYQVGUXLLZUYIUYPUVTUTVGUYPVKUVSWAGZDHLZUVTUYOU
    YSDVKUYOUTWQLZUTWSLZGUYSVTWACUTRVUAUVSVUBWACUTASWACUTTUAUBUCUYTVKUVSDHLZVKXBLZGUVTUVSWADVKRVUCUV
    SVUDUVJUVSDVKTDVKBSUAUBUBUCUYRVGUXPLZVGUXRLZGUYIUVSUVJUTVGRVUEUWMVUFUVJUTVGASUVJUTVGTUAUBUBUBUTV
    KVGEVAUDUBUCUYLVHUYIVKHLZVHUYJVKHLZMUYGUYIUYJVKVHVOVUGUWNVUHUUFVUGVHUWMVKHLZVHUVJVKHLZGUWNUWMUVJ
    VKVHRVUIUWMVUJUVCUWMVKVHTVKVHBSUAUBVKVHUUEVPUDUBUBUCUYHUMUWOLZUMUWHLZMUVFUWNUUFVGUMVOVUKUVDVULUV
    EVUKUMUXCLZUMUXELZGUVDUWMUVCVGUMRVUMXJVUNUVCVGUMASUVCVGUMTUAUBVGVHUMEVAUDUBUBUBVQUBVRVEUBUURUVBV
    GVHUUQVMVEUBWDUURUTVKWCEVJVEUBUBUBUDUEVS $.
$}

$( q13_22: PM *13.22, Vol. I (1910) p. 180: |- : (Ez, w) . z = x . w = y . ph(z, w) . <-> . ph(x, y). $)
${
  $d i j $.
  $d i m $.
  $d i ph2 $.
  $d i u $.
  $d i v $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j m $.
  $d j n $.
  $d j ph2 $.
  $d j u $.
  $d j v $.
  $d j w $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d m n $.
  $d m ph2 $.
  $d m v $.
  $d m w $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph2 $.
  $d n t $.
  $d n w $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 w $.
  $d ph2 z $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x z $.
  $d y z $.
  q13_22 $p |- ( ( ex2 ( \ z . ( \ w . ( ( ( z = x ) /\ ( w = y ) ) /\ ( ( ph2 z ) w ) ) ) ) ) <-> ( ( ph2 x ) y ) ) $=
    ( wident wa tap2 wap tlam tlam2 wex2 v.m v.i v.j wex wi t2_08 cv-refl df-ex2 v.v wn wall
    df-ex cv-bl2 bt-and0 bt-ident-l cv-bvac0 cv-and cv-trans cv-bap2a cv-red0 cv-bap0 cv-neg
    cv-all0 cv-sym cv-imp cv-mp v.n t3_27 q13_101 ded-a t3_26 qsyl ded-mp v.t ded-ex cv-bneg0
    cv-ball00 q13_15 qcomp q9_1 cv-cbv0 v.u qiffI )
    CCAFZDBFZGZDCEHIZGZDJKZLZBAEHZIZWDWBMNAFZOBFZGZONEHZIZGZOJZPZNJZWBWBQWBWMPZQWBRWBWBWBWNWBSZWBONW
    AHIZOJZPZNJZPZWNNOWATWTUAWSIZUBZUAJUCZUBZWNUAWSUDXDUAWMIZUBZUAJZUCZUBZWNXCXHXBXFUAXAXEWRWLNUAWRU
    AWQIZUBZUAJUCZUBZWLUAWQUDXMUAWKIZUBZUAJZUCZUBZWLXLXQXKXOUAXJXNWPWJOUAWPONVTCJZIZDJIZWJVTCDNOUEYA
    OWEVQGZDWHIZGZDJIZWJXTYDDOXTNVRCJZIZNVSCJZIZGYDVRVSCNUFYGYBYIYCYGNVPCJZIZNVQCJZIZGYBVPVQCNUFYKWE
    YMVQCNAUGVQCNUHUIUJCDNEUKUIUJULYEOYBDJIZOYCDJIZGWJYBYCDOUFYNWGYOWIYNOWEDJIZOVQDJZIZGWGWEVQDOUFYP
    WEYRWFWEDOUHDOBUGZUIUJDOWHUMUIUJUJUJULUNUOUNWLXRUAWKUDZUPUJUJULUNUOUNWNXIUAWMUDZUPUJUJUJUQURWBMA
    FZWFGZOMEHZIZGOJZPZGZWDQWBMWMIZGZWDQWDUUHUSUUFWBUUGUTUUHUUBUSBFZGZUSUUDIZGZGZWDQUUHUSUUFIZGZWDQU
    SWCIZWDUUOUUKUURWDQZUUOUUKUUSQUUOUSBWCVAVBUUOUULUUKUUOUUNUULUUHUUNUTZUULUUMVCVDZUUBUUKUTVDVEUUMU
    URUUOUUBUUMUURQZUUOUUBUVBQZUUOUUBMUSVFEHIVFJZIZAUVDIZQZQUVCMAUVDVAUUBUUBUVGUVBUUBSUVEUUMUVFUURVF
    USMEUKVFUSAEUKUQUQURVBUUOUULUUBUVAUUBUUKVCVDVEUUOUUNUUMUUTUULUUMUTVDVEVEUUOUUQWDWDUUHUUHUUNUUPUU
    HSUUPUUNUUPUSUUCOJZIZUSUUEOJZIZGUUNUUCUUEOUSUFUVIUULUVKUUMUVIUSUUBOJZIZUSWFOJZIZGUULUUBWFOUSUFUV
    MUUBUVOUUKUUBOUSUHOUSBUGUIUJOUSUUDUMUIUJUPUIWDSZUQURVGUUHUUJWDWDWBWBUUGUUIWOUUGUUBUABFZGZUAUUDIZ
    GZUBZUAJUCZUBZUUIUUGUAUUFIZUBZUAJUCZUBUWCUAUUFUDUWFUWBUWEUWAUAUWDUVTUWDUAUVHIZUAUVJIZGUVTUUCUUEO
    UAUFUWGUVRUWHUVSUWGUAUVLIZUAUVNIZGUVRUUBWFOUAUFUWIUUBUWJUVQUUBOUAUHOUABUGZUIUJOUAUUDUMUIUJUNUOUN
    UJUUIUWCUUIMXRNJZIZUWCWLXRNMYTULUWMMXQNJZIZUBUWCXQNMVHUWOUWBUWOMXONJZIZUAJUCUWBXONMUAVIUWQUWAUAU
    WQMXNNJZIZUBUWAXNNMVHUWSUVTUWSMWEUVQGZUAWHIZGZNJZIZUVTXNUXBNMXNUAWGOJIZUAWIOJIZGUXBWGWIOUAUFUXEU
    WTUXFUXAUXEUAWEOJIZUWJGUWTWEWFOUAUFUXGWEUWJUVQWEOUAUHUWKUIUJOUAWHUMUIUJZULUXDMUWTNJZIZMUXANJZIZG
    UVTUWTUXANMUFUXJUVRUXLUVSUXJMWENJZIZMUVQNJZIZGUVRWEUVQNMUFUXNUUBUXPUVQNMAUGUVQNMUHUIUJNUAMEUKUIU
    JUJUNUJUOUJUNUJUJUPUJUIUVPUQURVGWDWNQWDWBQWDAAFZWFGZOWCIZGZOJZPZWNWDUXQVQGZDWCIZGDJZPZQWDUYBQWDU
    XQBBFZGZWDGZUYFWDUYHWDWDUXQUYGUXQWDAVJVBUYGWDBVJVBVKWDRVKBUYEIZUYFQUYIUYFQBUYEVLUYJUYIUYFUYFUYJB
    UYCDJZIZBUYDDJZIZGUYIUYCUYDDBUFUYLUYHUYNWDUYLBUXQDJZIZBYQIZGUYHUXQVQDBUFUYPUXQUYQUYGUXQDBUHDBBUG
    UIUJDBWCUMUIUJUYFSUQURVDWDWDUYFUYBUVPUYFOUYEIZUBZOJZUCZUBZUYBOUYEUDVUBUAUYAIZUBZUAJUCZUBZUYBVUAV
    UEVUAUXQUVQGZUAWCIZGZUBZUAJUCZVUEUYSVUJOUAUAUYTIUAUYROJIZUBVUJUYROUAVHVULVUIVULVUCVUIUYRUXTOUAUY
    ROUYKIZOUYMIZGUXTUYCUYDDOUFVUMUXRVUNUXSVUMOUYOIZYRGUXRUXQVQDOUFVUOUXQYRWFUXQDOUHYSUIUJDOWCUMUIUJ
    ULVUCUAUXROJIZUAUXSOJIZGVUIUXRUXSOUAUFVUPVUGVUQVUHVUPUAUXQOJIZUWJGVUGUXQWFOUAUFVURUXQUWJUVQUXQOU
    AUHUWKUIUJOUAWCUMUIUJZUJUNUJVMVUJVUDUAVUIVUCVUCVUIVUSUPUNUOZUJUNUYBVUFUAUYAUDUPZUJUJUQURAWMIZWNQ
    UYBWNQAWMVLVVBUYBWNWNVVBVUKUBZUYBVVBAUWLIZVVCWLXRNAYTULVVDAUWNIZUBVVCXQNAVHVVEVUKVVEAUWPIZUAJUCV
    UKXONAUAVIVVFVUJUAVVFAUWRIZUBVUJXNNAVHVVGVUIVVGAUXCIZVUIXNUXBNAUXHULVVHAUXIIZAUXKIZGVUIUWTUXANAU
    FVVIVUGVVJVUHVVIAUXMIZAUXOIZGVUGWEUVQNAUFVVKUXQVVLUVQNAAUGUVQNAUHUIUJNUAAEUKUIUJUJUNUJUOUJUNUJUJ
    VVCVUFUYBVUKVUEVUTUNVVAUJUJWNSUQURVDWDWDWNWBUVPWNXIWBUUAXINUAWAHIZNJZPZUAJZPZWBXIOVVPIZUBZOJZUCZ
    UBZVVQXHVWAXHVNAFZUVQGZUAVNEHZIZGZUBZUAJZUCZUBZUBZVNJUCZVWAXHVWCVFBFZGZVFVWEIZGZUBZVFJUCZUBZUBZV
    NJUCVWMXFVXAUAVNVNXGIVNXEUAJIZUBVXAXEUAVNVHVXBVWTVXBVNUAAFZVNBFZGZVNUAEHZIZGZUBZVNJZUCZUBZUAJIZV
    WTXEVXLUAVNXEUAUWLIZVXLWLXRNUAYTULVXNUAUWNIZUBVXLXQNUAVHVXOVXKVXOUAWEVXDGZVNWHIZGZUBZVNJUCZNJIZV
    XKXQVXTNUAXOVXSUAVNVNXPIVNXNUAJIZUBVXSXNUAVNVHVYBVXRVYBVNUXBUAJIZVXRXNUXBUAVNUXHULVYCVNUWTUAJIZV
    NUXAUAJIZGVXRUWTUXAUAVNUFVYDVXPVYEVXQVYDVNWEUAJIZVNUVQUAJZIZGVXPWEUVQUAVNUFVYFWEVYHVXDWEUAVNUHUA
    VNBUGUIUJUAVNWHUMUIUJUJUNUJVMULVYAUAVXSNJIZVNJUCVXKVXSNUAVNVIVYIVXIVNVYIUAVXRNJIZUBVXIVXRNUAVHVY
    JVXHVYJUAVXPNJIZUAVXQNJIZGVXHVXPVXQNUAUFVYKVXEVYLVXGVYKUAUXMIZUAVXDNJIZGVXEWEVXDNUAUFVYMVXCVYNVX
    DNUAAUGVXDNUAUHUIUJNVNUAEUKUIUJUNUJUOUJUJUNUJUJULVXMVNVXKUAJIZUBVWTVXKUAVNVHVYOVWSVYOVNVXCVWNGZV
    FVXFIZGZUBZVFJUCZUAJIZVWSVXKVYTUAVNVXIVYSVNVFVFVXJIVFVXHVNJIZUBVYSVXHVNVFVHWUBVYRWUBVFVXEVNJIZVF
    VXGVNJIZGVYRVXEVXGVNVFUFWUCVYPWUDVYQWUCVFVXCVNJIZVFVXDVNJZIZGVYPVXCVXDVNVFUFWUEVXCWUGVWNVXCVNVFU
    HVNVFBUGUIUJVNVFVXFUMUIUJUNUJVMULWUAVNVYSUAJIZVFJUCVWSVYSUAVNVFVIWUHVWRVFWUHVNVYRUAJIZUBVWRVYRUA
    VNVHWUIVWQWUIVNVYPUAJIZVNVYQUAJIZGVWQVYPVYQUAVNUFWUJVWOWUKVWPWUJVNVXCUAJZIZVNVWNUAJIZGVWOVXCVWNU
    AVNUFWUMVWCWUNVWNUAVNAUGVWNUAVNUHUIUJUAVFVNEUKUIUJUNUJUOUJUJUNUJUJUNUJVMVXAVWLVNVWTVWKVWSVWJVWJV
    WSVWHVWRUAVFVFVWIIVFVWGUAJIZUBVWRVWGUAVFVHWUOVWQWUOVFVWDUAJIZVFVWFUAJIZGVWQVWDVWFUAVFUFWUPVWOWUQ
    VWPWUPVFVWCUAJIZVFVYGIZGVWOVWCUVQUAVFUFWURVWCWUSVWNVWCUAVFUHUAVFBUGUIUJUAVFVWEUMUIUJUNUJVMUPUNUN
    UOUJVWAVWMVVSVWLOVNVNVVTIVNVVROJIZUBVWLVVROVNVHWUTVWKWUTVNOAFZVXDGZVNOEHZIZGZUBZVNJZUCZUBZOJIZVW
    KVVRWVIOVNVVROVNVVNIZUBZVNJUCZUBZUAJIZWVIVVOWVNUAOVNVVNUDULWVOOWVMUAJIZUBWVIWVMUAOVHWVPWVHWVPOWV
    LUAJIZVNJUCWVHWVLUAOVNVIWVQWVFVNWVQOWVKUAJIZUBWVFWVKUAOVHWVRWVEWVROVXHUAJIZWVEWVKVXHUAOWVKVNNUAX
    SIZDJIZNJIZVXHVVMWWANVNVTCDUANUEULWWBVNVXCNBFZGZNVXFIZGZNJIZVXHWWAWWFNVNWWANVXCVQGZDVXFIZGZDJIZW
    WFWVTWWJDNWVTUAYFIZUAYHIZGWWJVRVSCUAUFWWLWWHWWMWWIWWLUAYJIZUAYLIZGWWHVPVQCUAUFWWNVXCWWOVQCUAAUGV
    QCUAUHUIUJCDUAEUKUIUJULWWKNWWHDJIZNWWIDJIZGWWFWWHWWIDNUFWWPWWDWWQWWEWWPNVXCDJIZNYQIZGWWDVXCVQDNU
    FWWRVXCWWSWWCVXCDNUHDNBUGUIUJDNVXFUMUIUJUJULWWGVNWWDNJIZVNWWENJIZGVXHWWDWWENVNUFWWTVXEWXAVXGWWTV
    NVXCNJIZVNWWCNJIZGVXEVXCWWCNVNUFWXBVXCWXCVXDVXCNVNUHNVNBUGUIUJNVNVXFUMUIUJUJUJULWVSOVXEUAJIZOVXG
    UAJIZGWVEVXEVXGUAOUFWXDWVBWXEWVDWXDOWULIZOVXDUAJIZGWVBVXCVXDUAOUFWXFWVAWXGVXDUAOAUGVXDUAOUHUIUJU
    AVNOEUKUIUJUJUNUJUOUJUNUJUJULWVJVNWVHOJIZUBVWKWVHOVNVHWXHVWJWXHVNWVAUVQGZUAWVCIZGZUBZUAJUCZOJIZV
    WJWVHWXMOVNWVFWXLVNUAUAWVGIUAWVEVNJIZUBWXLWVEVNUAVHWXOWXKWXOUAWVBVNJIZUAWVDVNJIZGWXKWVBWVDVNUAUF
    WXPWXIWXQWXJWXPUAWVAVNJIZUAWUFIZGWXIWVAVXDVNUAUFWXRWVAWXSUVQWVAVNUAUHVNUABUGUIUJVNUAWVCUMUIUJUNU
    JVMULWXNVNWXLOJIZUAJUCVWJWXLOVNUAVIWXTVWHUAWXTVNWXKOJIZUBVWHWXKOVNVHWYAVWGWYAVNWXIOJIZVNWXJOJIZG
    VWGWXIWXJOVNUFWYBVWDWYCVWFWYBVNWVAOJIZVNUVQOJIZGVWDWVAUVQOVNUFWYDVWCWYEUVQOVNAUGUVQOVNUHUIUJOUAV
    NEUKUIUJUNUJUOUJUJUNUJUJUNUJVMUPUJUNVVQVWBOVVPUDUPUJWBVVQUANWATUPUJUJUQURVO $.
$}

$( desc-from: [(ix)(ph x)] . ps(ix)(ph x) from ph x . <->_x . x = b and ps b: *14.01 with *10.24. $)
${
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vc $.
  $d ps u $.
  $d ps v $.
  $d ps vc $.
  $d t u $.
  $d t v $.
  $d t vc $.
  $d u v $.
  $d u vc $.
  $d u x $.
  $d v vb $.
  $d v vc $.
  $d v x $.
  $d vb x $.
  $d vc x $.
  desc-from $p |- ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( ps vb ) ) -> ( desc ph ps ) ) $=
    ( v.vc wident tlam wfiff wap wa wex wi wdesc q9_1 v.v wb wall bt-and0 df-fiff cv-red0
    cv-ball00 bt-iff0 cv-bvac0 bt-ident-l bt-ident-r cv-trans cv-iff cv-all0 cv-bap0 cv-and
    cv-refl cv-sym wn df-ex v.u v.t cv-bneg0 cv-cbv0 cv-neg df-desc cv-imp cv-mp )
    DBAEFAGZHZECIZJEGZIZVFKZLBADFAGZHZDCIZJZBCMZLDVFNVGVLVHVMVGOBIZODFZPZOGQZVKJZVLVGDVDEGZIZDVEEGZI
    ZJVRVDVEEDRVTVQWBVKVTDVNOVCIZPZOGZQZEGZIZVQVDWFEDOBVCSZTWHDWDEGIZOGQVQWDEDOUAWJVPOWJDVNEGIZDWCEG
    IZPVPVNWCEDUBWKVNWLVOVNEDUCWLDOEFZEGIVOWCWMEDAOEUDZTEDOUEUFUGUFUHUFUFEDCUIUJUFVQVJVKVKVQVNOVIIZP
    ZOGQZVJVPWPOVNVNVOWOVNUKWOVOAODUDULUGUHVJWQOBVISULUFVKUKUJUFVHOVFIZUMZOGZQZUMZVMOVFUNXBBWMOGZHZV
    EJEGZKZVMXBUOXEIZUMZUOGQZUMZXFXAXIXAUPBIZUPUOFZPZUPGQZUOCIZJZUMZUOGQXIWSXQOUOUOWTIUOWROGIZUMXQWR
    OUOUQXRXPXRUOUOBIZUOOFZPZUOGZQZOCIZJZOGIZXPWRYEOUOWROVSIZOWAIZJYEVDVEEORYGYCYHYDYGOWGIZYCVDWFEOW
    ITYIOXSUOEFZPZUOGQZEGIZYCWFYLEOWDYKOUOUOWEIUOVNOGIZUOWCOGIZPYKVNWCOUOUBYNXSYOYJOUOBUIYOUOXCIZYJW
    CWMOUOWNTOUOEUDZUFUGUFURTYMOYKEGIZUOGQYCYKEOUOUAYRYAUOYROXSEGIZOYJEGIZPYAXSYJEOUBYSXSYTXTXSEOUCE
    OUOUEUGUFUHUFUFUFEOCUIUJUFTYFUOYCOGIZUOYDOGIZJXPYCYDOUORUUAXNUUBXOUUAUOXKUPOFZPZUPGQZOGIZXNYCUUE
    OUOYAUUDUOUPUPYBIUPXSUOGIZUPXTUOGIZPUUDXSXTUOUPUBUUGXKUUHUUCUOUPBUIZUOUPOUDUGUFURTUUFUOUUDOGIZUP
    GQXNUUDOUOUPUAUUJXMUPUUJUOXKOGIZUOUUCOGIZPXMXKUUCOUOUBUUKXKUULXLXKOUOUCOUOUPUEUGUFUHUFUFOUOCUIUJ
    UFUFUSUFURXQXHUOXPXGXGXPXGUOXDEGIZUOWAIZJXPXDVEEUORUUMXNUUNXOUUMUOXSYPPZUOGZQZEGIZXNXDUUQEUOUOBX
    CSTUURUOXKUPEFZPZUPGQZEGIZXNUUQUVAEUOUUOUUTUOUPUPUUPIUUGUPYPUOGIZPUUTXSYPUOUPUBUUGXKUVCUUSUUIUVC
    UPYJUOGIUUSYPYJUOUPYQTUOUPEUDUFUGUFURTUVBUOUUTEGIZUPGQXNUUTEUOUPUAUVDXMUPUVDUOXKEGIZUOUUSEGIZPXM
    XKUUSEUOUBUVEXKUVFXLXKEUOUCEUOUPUEUGUFUHUFUFUFEUOCUIUJUFULUSUHUFUSXFXJUOXEUNULUFVMXFOBCEUTULUFUF
    VAVB $.
$}

$( ded-desc: the use of [(ix)(ph x)] . ps(ix)(ph x): *14.01 with ded-ex. $)
${
  $d h vb $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph vc $.
  $d ps u $.
  $d ps v $.
  $d ps vb $.
  $d ps vc $.
  $d q vb $.
  $d t u $.
  $d t v $.
  $d t vc $.
  $d u v $.
  $d u vc $.
  $d u x $.
  $d v vb $.
  $d v vc $.
  $d v x $.
  $d vb vc $.
  $d vb x $.
  $d vc x $.
  ded-desc.1 $e |- ( h -> ( desc ph ps ) ) $.
  ded-desc.2 $e |- ( ( h /\ ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( ps vb ) ) ) -> q ) $.
  ded-desc $p |- ( h -> q ) $=
    ( v.vc wident tlam wfiff wap wa wdesc wi wex cv-refl v.v df-desc v.u wn wall df-ex v.t wb
    bt-and0 df-fiff cv-red0 bt-iff0 cv-bap0 bt-ident-l cv-trans cv-iff cv-cbv0 cv-ball00
    cv-bvac0 bt-ident-r cv-all0 cv-and cv-sym cv-neg cv-imp cv-mp ded-ex )
    ABFDCIJCKZLZIEMZNIKZBDEOZPBVIQZPGBBVJVKBRZVJDISJIKZLZSEMZNSKZQZVKIDESTVQUAVPMZUBZUAKUCZUBZVKUAVP
    UDWAUAVIMZUBZUAKUCZUBZVKVTWDVSWCUAVRWBVRUEDMZUEUAJZUFZUEKUCZUAEMZNZWBVRUAVNSKMZUAVOSKMZNWKVNVOSU
    AUGWLWIWMWJWLUAUADMZUAVMMZUFZUAKZUCZSKMZWIVNWRSUAUADVMUHUIWSUAWFUESJZUFZUEKUCZSKMZWIWRXBSUAWPXAU
    AUEUEWQMUEWNUAKMZUEWOUAKMZUFXAWNWOUAUEUJXDWFXEWTUAUEDUKXEUEUASJZUAKMWTWOXFUAUEIUASULUIUAUESULUMU
    NUMUOUIXCUAXASKMZUEKUCWIXASUAUEUPXGWHUEXGUAWFSKMZUAWTSKMZUFWHWFWTSUAUJXHWFXIWGWFSUAUQSUAUEURUNUM
    USUMUMUMSUAEUKUTUMWKSDMZSUAJZUFZSKZUCZWJNZWBWIXNWJWJXNWIXLWHSUEUEXMMUEXJSKMZUEXKSKMZUFWHXJXKSUEU
    JXPWFXQWGSUEDUKSUEUAULUNUMUOVAWJRUTWBXOWBUAVGIKZMZUAVHIKZMZNXOVGVHIUAUGXSXNYAWJXSUAXJSVFMZUFZSKU
    CZIKZMZXNVGYDIUASDVFUHZUIYFUAYCIKZMZSKUCXNYCIUASUPYIXLSYIUAXJIKZMZUAYBIKZMZUFXLXJYBIUAUJYKXJYMXK
    XJIUAUQYMUASIJZIKZMXKYBYNIUACSIULZUIIUASURUMUNUMUSUMUMIUAEUKUTUMVAUMUMVBUSVBVKWEUAVIUDVAUMUMUMVC
    VDBDCFJCKZLZFEMZNZNZAPBFVIMZNZAPHUUAUUCAABBYTUUBVLYTXJSFJZUFZSKUCZYSNZUUBYRUUFYSYSYRXJSYQMZUFZSK
    UCUUFSDYQUHUUIUUESXJXJUUHUUDXJRCSFULUNUSUMYSRUTUUBUUGUUBFXRMZFXTMZNUUGVGVHIFUGUUJUUFUUKYSUUJFYEM
    ZUUFVGYDIFYGUIUULFYHMZSKUCUUFYCIFSUPUUMUUESUUMFYJMZFYLMZUFUUEXJYBIFUJUUNXJUUOUUDXJIFUQUUOFYOMUUD
    YBYNIFYPUIIFSURUMUNUMUSUMUMIFEUKUTUMVAUMUTARVCVDVE $.
$}

$( descex-from: E!(ix)(ph x) from ph x . <->_x . x = b: *14.02 with *10.24. $)
${
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vc $.
  $d t u $.
  $d t v $.
  $d t vc $.
  $d u v $.
  $d u vc $.
  $d u x $.
  $d v vb $.
  $d v vc $.
  $d v x $.
  $d vb x $.
  $d vc x $.
  descex-from $p |- ( ( fiff ph ( \ x . ( x = vb ) ) ) -> ( descex ph ) ) $=
    ( v.vc wident tlam wfiff wap wex wi wdescex q9_1 v.v wb wall df-fiff cv-red0 cv-ball00
    bt-iff0 cv-bvac0 bt-ident-l bt-ident-r cv-trans cv-iff cv-all0 cv-refl cv-sym wn df-ex v.u
    v.t cv-bneg0 cv-bap0 cv-cbv0 cv-neg df-descex cv-imp cv-mp )
    CBADEAFZGZDFZHZVAIZJBACEAFZGZBKZJCVALVBVEVCVFVBMBHZMCEZNZMFOZVEVBCVGMUSHZNZMFZOZDFZHZVJUTVNDCMBU
    SPZQVPCVLDFHZMFOVJVLDCMRVRVIMVRCVGDFHZCVKDFHZNVIVGVKDCSVSVGVTVHVGDCTVTCMDEZDFHVHVKWADCAMDUAZQDCM
    UBUCUDUCUEUCUCVJVGMVDHZNZMFOZVEVIWDMVGVGVHWCVGUFWCVHAMCUAUGUDUEVEWEMBVDPUGUCUCVCMVAHZUHZMFZOZUHZ
    VFMVAUIWJBWAMFZGZDFZIZVFWJUJWMHZUHZUJFOZUHZWNWIWQWIUKBHZUKUJEZNZUKFOZUHZUJFOWQWGXCMUJUJWHHUJWFMF
    HZUHXCWFMUJULXDXBXDUJUJBHZUJMEZNZUJFZOZMFHZXBWFXIMUJWFMVOHZXIUTVNDMVQQXKMXEUJDEZNZUJFOZDFHZXIVNX
    NDMVLXMMUJUJVMHUJVGMFHZUJVKMFHZNXMVGVKMUJSXPXEXQXLMUJBUMXQUJWKHZXLVKWAMUJWBQMUJDUAZUCUDUCUNQXOMX
    MDFHZUJFOXIXMDMUJRXTXGUJXTMXEDFHZMXLDFHZNXGXEXLDMSYAXEYBXFXEDMTDMUJUBUDUCUEUCUCUCQXJUJWSUKMEZNZU
    KFOZMFHZXBXIYEMUJXGYDUJUKUKXHHUKXEUJFHZUKXFUJFHZNYDXEXFUJUKSYGWSYHYCUJUKBUMZUJUKMUAUDUCUNQYFUJYD
    MFHZUKFOXBYDMUJUKRYJXAUKYJUJWSMFHZUJYCMFHZNXAWSYCMUJSYKWSYLWTWSMUJTMUJUKUBUDUCUEUCUCUCUOUCUNXCWP
    UJXBWOWOXBWOUJXEXRNZUJFZOZDFHZXBWLYODUJUJBWKPQYPUJWSUKDEZNZUKFOZDFHZXBYOYSDUJYMYRUJUKUKYNHYGUKXR
    UJFHZNYRXEXRUJUKSYGWSUUAYQYIUUAUKXLUJFHYQXRXLUJUKXSQUJUKDUAUCUDUCUNQYTUJYRDFHZUKFOXBYRDUJUKRUUBX
    AUKUUBUJWSDFHZUJYQDFHZNXAWSYQDUJSUUCWSUUDWTWSDUJTDUJUKUBUDUCUEUCUCUCUGUOUEUCUOWNWRUJWMUIUGUCVFWN
    MBDUPUGUCUCUQUR $.
$}

$( ded-descex: the use of E!(ix)(ph x): *14.02 with ded-ex. $)
${
  $d h vb $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph vc $.
  $d q vb $.
  $d t u $.
  $d t v $.
  $d t vc $.
  $d u v $.
  $d u vc $.
  $d u x $.
  $d v vb $.
  $d v vc $.
  $d v x $.
  $d vb vc $.
  $d vb x $.
  $d vc x $.
  ded-descex.1 $e |- ( h -> ( descex ph ) ) $.
  ded-descex.2 $e |- ( ( h /\ ( fiff ph ( \ x . ( x = vb ) ) ) ) -> q ) $.
  ded-descex $p |- ( h -> q ) $=
    ( v.vc wident tlam wfiff wdescex wi wex cv-refl v.v df-descex v.u wap wn wall df-ex v.t wb
    df-fiff cv-red0 bt-iff0 cv-bap0 bt-ident-l cv-trans cv-iff cv-cbv0 cv-ball00 cv-bvac0
    bt-ident-r cv-all0 cv-sym cv-neg cv-imp cv-mp wa cv-and ded-ex )
    ABEDCHICJZKZHJZBDLZMBVFNZMFBBVGVHBOZVGDHPIHJZKZPJZNZVHHDPQVMRVLSZTZRJUAZTZVHRVLUBVQRVFSZTZRJUAZT
    ZVHVPVTVOVSRVNVRVNUCDSZUCRIZUDZUCJUAZVRVNRRDSZRVJSZUDZRJZUAZPJSZWEVKWJPRRDVJUEUFWKRWBUCPIZUDZUCJ
    UAZPJSZWEWJWNPRWHWMRUCUCWISUCWFRJSZUCWGRJSZUDWMWFWGRUCUGWPWBWQWLRUCDUHWQUCRPIZRJSWLWGWRRUCHRPUIU
    FRUCPUIUJUKUJULUFWORWMPJSZUCJUAWEWMPRUCUMWSWDUCWSRWBPJSZRWLPJSZUDWDWBWLPRUGWTWBXAWCWBPRUNPRUCUOU
    KUJUPUJUJUJWEPDSZPRIZUDZPJZUAZVRXFWEXDWDPUCUCXESUCXBPJSZUCXCPJSZUDWDXBXCPUCUGXGWBXHWCPUCDUHPUCRU
    IUKUJULUQVRXFVRRXBPVDSZUDZPJUAZHJZSZXFVEXKHRPDVDUEZUFXMRXJHJZSZPJUAXFXJHRPUMXPXDPXPRXBHJZSZRXIHJ
    ZSZUDXDXBXIHRUGXRXBXTXCXBHRUNXTRPHIZHJZSXCXIYAHRCPHUIZUFHRPUOUJUKUJUPUJUJUQUJUJURUPURVHWARVFUBUQ
    UJUJUJUSUTBDCEICJZKZVAZAMBEVFSZVAZAMGYFYHAABBYEYGVIYEXBPEIZUDZPJUAZYGYEXBPYDSZUDZPJUAYKPDYDUEYMY
    JPXBXBYLYIXBOCPEUIUKUPUJYGYKYGEXLSZYKVEXKHEXNUFYNEXOSZPJUAYKXJHEPUMYOYJPYOEXQSZEXSSZUDYJXBXIHEUG
    YPXBYQYIXBHEUNYQEYBSYIXIYAHEYCUFHEPUOUJUKUJUPUJUJUQUJVBAOUSUTVC $.
$}

$( only-sat: from ph x . <->_x . x = b, ph b. $)
${
  $d vb x $.
  only-sat $p |- ( ( fiff ph ( \ x . ( x = vb ) ) ) -> ( ph vb ) ) $=
    ( wap wident tlam wfiff wb t2_08 wi fiff-at cv-refl bt-ident-l cv-iff cv-imp cv-mp qsyl
    q13_15 ded-a ded-iffr )
    CBDZCCEZBACEAFZGZUDUDUAUBHZUDIUDUACUCDZHZJUDUEJCBUCKUDUDUGUEUDLUAUAUFUBUALACCMNOPQUBUDCRST $.
$}

$( only-ident: in ph x . <->_x . x = b, c for b if b = c. $)
${
  $d i m $.
  $d i v $.
  $d i vc $.
  $d m ph $.
  $d m vb $.
  $d m vc $.
  $d m x $.
  $d ph v $.
  $d v vc $.
  $d v x $.
  $d vb x $.
  $d vc x $.
  only-ident $p |- ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( vb = vc ) ) -> ( fiff ph ( \ x . ( x = vc ) ) ) ) $=
    ( wident tlam wfiff wa v.i wi v.m wap wb t3_26 t2_08 qsyl fiff-at cv-refl bt-ident-l cv-iff
    cv-imp cv-mp t3_27 ded-iff qcomp q13_17 t3_3 ax-mp q13_16 ded-a ded-iffr ded-iffi cv-sym
    ded-fiff v.v wall df-fiff cv-trans cv-all0 )
    BACEAFZGZCDEZHZBIDEIFZGZJVCBADEAFZGZJVCKBVDVCKBLZKDEZMZJVCVHKVDLZMZJVHVIVCVCVHHZVIJVCVHVIJJVMKCE
    ZVBHVIVMVNVBVHVNVMVMVCVHVNMZVCVHNZVCVAVOVCVCVAVCOZVAVBNPVAVHKUTLZMZJVAVOJKBUTQVAVAVSVOVARVHVHVRV
    NVHRZAKCSTUAUBPZPVCVHUCUDVMVCVBVPVCVCVBVQVAVBUCPZPUEKCDUFPVCVHVIUGUHVCVIHZVHJVCVIVHJJVHVNWCWCVCV
    OVCVINZWAPWCVIDCEZHVNWCVIWEVCVIUCWCVCWEWDVBWEVCVBWEMVCCDUIUJWBUDPUEKDCUFPUKVCVIVHUGUHULVCVCVJVLV
    CRZVHVHVIVKVTVKVIIKDSUMTUAUBUNVCVCVEVGWFVEUOBLZUOVDLZMZUOFUPZVGUOBVDUQWJWGUOVFLZMZUOFUPZVGWIWLUO
    WGWGWHWKWGRWHUODEZWKIUODSWKWNAUODSUMURTUSVGWMUOBVFUQUMURURUAUB $.
$}

$( only-desc: ph x . <->_x . x = b if and only if (ix)(ph x) = b: the first equivalence of *14.202. $)
${
  $d m ph $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d vb x $.
  $d vb y $.
  only-desc $p |- ( ( fiff ph ( \ x . ( x = vb ) ) ) <-> ( desc ph ( \ y . ( y = vb ) ) ) ) $=
    ( wident tlam wfiff wdesc wa t2_08 q13_15 ded-a qcomp wap wi desc-from cv-refl bt-ident-l
    cv-and cv-imp cv-mp qsyl v.m t3_27 t3_26 only-ident cv-sym ded-desc qiffI )
    CADEAFGZCBDEBFZHZUJUJDDEZIZULUJUJUMUJJUMUJDKLMUJDUKNZIZULOUNULOACUKDPUPUNULULUJUJUOUMUJQZBDDRSUL
    QZTUAUBUJULACUKUCULJULCAUCEAFGZUCDEZIZIZUJOULUSUCUKNZIZIZUJOVBVAUJVBUSUTVBVAUSULVAUDZUSUTUEUBVBV
    AUTVFUSUTUDUBMACUCDUFUBVBVEUJUJULULVAVDURUSUSUTVCUSQVCUTBUCDRUGSSUQTUAUHUI $.
$}

$( desc2-from: f{(ix)(ph x), (ix)(ps x)} from ph x . <->_x . x = b, ps x . <->_x . x = c and f(b, c). $)
${
  $d i ph $.
  $d i ph2 $.
  $d i ps $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i vb $.
  $d i x $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d t u $.
  $d t v $.
  $d t vb $.
  $d t x $.
  $d u v $.
  $d u x $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d vc x $.
  desc2-from $p |- ( ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( fiff ps ( \ x . ( x = vc ) ) ) ) /\ ( ( ph2 vb ) vc ) ) -> ( desc2 ph ps ph2 ) ) $=
    ( wident tlam wfiff wa tap2 wap v.i wdesc wex wi wdesc2 t2_08 t3_26 qsyl t3_27 qcomp
    desc-from q9_1 v.v wb wall v.t wn bt-and0 df-fiff cv-red0 cv-ball00 bt-iff0 cv-bvac0
    bt-ident-l bt-ident-r cv-trans cv-iff cv-all0 v.u df-desc df-ex cv-bneg0 cv-bap0 cv-cbv0
    cv-and cv-bsh0 cv-bap2a cv-neg cv-refl cv-sym cv-imp cv-mp df-desc2 )
    BAEGAHZIZCAFGAHIZJZFEDKZLZJZBAMGAHZIZCMDKZNZJMHZOZPWBBCDQZPWBVQCVTNZJZWHWBVQWJWBVSVQWBWBVSWBRZVS
    WASTZVQVRSTWBVRWAJWJWBVRWAWBVSVRWMVQVRUATWBWBWAWLVSWAUATUBACVTFUCTUBEWGLZWHPWKWHPEWGUDWNWKWHWHWN
    UEBLZUEEGZUFZUEHUGZMCLZMUHGZUFZMHUGZUHVTLZJZUIZUHHZUGZUIZJZWKWNEWDMHZLZEWFMHZLZJXIWDWFMEUJXKWRXM
    XHXKEWOUEWCLZUFZUEHZUGZMHZLZWRWDXQMEUEBWCUKZULXSEXOMHLZUEHUGWRXOMEUEUMYAWQUEYAEWOMHLZEXNMHLZUFWQ
    WOXNMEUNYBWOYCWPWOMEUOYCEUEMGZMHZLWPXNYDMEAUEMUPZULMEUEUQURUSURUTURURXMECUEVAGZUEHZIZVAWELZJVAHZ
    OZMHZLZXHWFYLMEUECWEVAVBZULYNEUHYKLZUIZUHHUGZUIZMHZLZXHYLYSMEUHYKVCZULUUAEYRMHZLZUIXHYRMEVDUUDXG
    UUDEYQMHZLZUHHUGXGYQMEUHUMUUFXEUHUUFEYPMHZLZUIXEYPMEVDUUHXDUUHEXBUHWELZJZMHZLZXDYPUUJMEYPUHYIVAH
    LZUHYJVAHLZJUUJYIYJVAUHUJUUMXBUUNUUIUUMUHUHCLZUHYHLZUFZUHHZUGZVAHLZXBYIUUSVAUHUHCYHUKULUUTUHWSMV
    AGZUFZMHUGZVAHLZXBUUSUVCVAUHUUQUVBUHMMUURLMUUOUHHLZMUUPUHHLZUFUVBUUOUUPUHMUNUVEWSUVFUVAUHMCVEUVF
    MUHVAGZUHHLUVAUUPUVGUHMUEUHVAUPULUHMVAUPURUSURVFULUVDUHUVBVAHLZMHUGXBUVBVAUHMUMUVHXAMUVHUHWSVAHL
    ZUHUVAVAHLZUFXAWSUVAVAUHUNUVIWSUVJWTWSVAUHUOVAUHMUQUSURUTURURURVAUHWEVEVGURZULUULEXBMHZLZEUUIMHZ
    LZJXDXBUUIMEUJUVMXBUVOXCXAMEVHMUHEDVIVGURURVJURUTURVJURURURVGURWRVQXHWJWRWOUEVPLZUFZUEHUGZVQWQUV
    QUEWOWOWPUVPWOVKUVPWPAUEEUPVLUSUTVQUVRUEBVPUKVLURXHCUHMGUHHZIZMVTLZJMHZOZWJXHUEUWBLZUIZUEHUGZUIZ
    UWCXGUWFXGWSMUEGZUFZMHUGZUEVTLZJZUIZUEHUGUWFXEUWMUHUEUEXFLUEXDUHHLZUIUWMXDUHUEVDUWNUWLUWNUEXBUHH
    ZLZUEXCUHHLZJUWLXBXCUHUEUJUWPUWJUWQUWKUWPUEXAUHHZLZMHUGUWJXAUHUEMUMUWSUWIMUWSUEWSUHHZLZUEWTUHHZL
    ZUFUWIWSWTUHUEUNUXAWSUXCUWHWSUHUEUOUHUEMUQUSURUTURUHUEVTVEVGURVJURVFUWMUWEUEUWLUWDUWLVACLZVAUEGZ
    UFZVAHZUGZUWKJZUWDUWJUXHUWKUWKUXHUWJUXFUWIVAMMUXGLMUXDVAHLZMUXEVAHLZUFUWIUXDUXEVAMUNUXJWSUXKUWHV
    AMCVEVAMUEUPUSURVFVLUWKVKVGUWDUXIUWDUEUVTMHLZUEUWAMHLZJUXIUVTUWAMUEUJUXLUXHUXMUWKUXLUEUECLZUEUVS
    LZUFZUEHZUGZMHLZUXHUVTUXRMUEUECUVSUKULUXSUEUXDVAMGZUFZVAHUGZMHLZUXHUXRUYBMUEUXPUYAUEVAVAUXQLVAUX
    NUEHZLZVAUXOUEHLZUFUYAUXNUXOUEVAUNUYEUXDUYFUXTUEVACVEUYFVAYDUEHLZUXTUXOYDUEVAUHUEMUPULUEVAMUPZUR
    USURVFULUYCUEUYAMHLZVAHUGUXHUYAMUEVAUMUYIUXFVAUYIUEUXDMHLZUEUXTMHLZUFUXFUXDUXTMUEUNUYJUXDUYKUXEU
    XDMUEUOMUEVAUQZUSURUTURURURMUEVTVEVGURVLURVJUTURVJUWCUWGUEUWBVCVLURWJUWCUHCVTMVBVLURVGURWHVKVMVN
    TWBWBWHWIWBVKWHUEWGLZUIZUEHZUGZUIZWIUEWGVCUYQBCUEDKZNZUEHZNZWIUYQBUVAMHZIZVAUYTLZJVAHZOZVUAUYQUH
    VUELZUIZUHHUGZUIZVUFUYPVUIUYPVABLZVAUHGZUFZVAHUGZUVCVAUHDKZLZJZUIZVAHUGZUIZJZUIZUHHUGVUIUYNVVBUE
    UHUHUYOLUHUYMUEHLZUIVVBUYMUEUHVDVVCVVAVVCUHVUKUXEUFZVAHUGZXBUHUYRLZJZUIZUHHZUGZUIZJZUEHLZVVAUYMV
    VLUEUHUYMUEXJLZUEXLLZJVVLWDWFMUEUJVVNVVEVVOVVKVVNUEXRLZVVEWDXQMUEXTULVVPUEVUKUXTUFZVAHUGZMHLZVVE
    XQVVRMUEXOVVQUEVAVAXPLVAWOUEHLZVAXNUEHLZUFVVQWOXNUEVAUNVVTVUKVWAUXTUEVABVEZVWAUYGUXTXNYDUEVAYFUL
    UYHURUSURVFULVVSUEVVQMHLZVAHUGVVEVVQMUEVAUMVWCVVDVAVWCUEVUKMHLZUYKUFVVDVUKUXTMUEUNVWDVUKUYKUXEVU
    KMUEUOUYLUSURUTURURURVVOUEYMLZVVKWFYLMUEYOULVWEUEYTLZVVKYLYSMUEUUBULVWFUEUUCLZUIVVKYRMUEVDVWGVVJ
    VWGUEUUELZUHHUGVVJYQMUEUHUMVWHVVHUHVWHUEUUGLZUIVVHYPMUEVDVWIVVGVWIUEUUKLZVVGYPUUJMUEUVKULVWJUEUV
    LLZUEUVNLZJVVGXBUUIMUEUJVWKXBVWLVVFXAMUEVHMUHUEDVIVGURURVJURUTURVJURURURVGURULVVMUHVVEUEHLZUHVVK
    UEHLZJVVAVVEVVKUEUHUJVWMVUNVWNVUTVWMUHVVDUEHLZVAHUGVUNVVDUEUHVAUMVWOVUMVAVWOUHVUKUEHLZUHUXEUEHLZ
    UFVUMVUKUXEUEUHUNVWPVUKVWQVULVUKUEUHUOUEUHVAUQUSURUTURVWNUHVVJUEHLZUIVUTVVJUEUHVDVWRVUSVWRUHUVCV
    AUYRLZJZUIZVAHUGZUEHLZVUSVVJVXBUEUHVVHVXAUHVAVAVVILVAVVGUHHLZUIVXAVVGUHVAVDVXDVWTVXDVAUWOLZVAVVF
    UHHZLZJVWTXBVVFUHVAUJVXEUVCVXGVWSVXEVAUWRLZMHUGUVCXAUHVAMUMVXHUVBMVXHVAUWTLZVAUXBLZUFUVBWSWTUHVA
    UNVXIWSVXJUVAWSUHVAUOUHVAMUQUSURUTURUHVAUYRVEVGURVJURVFULVXCUHVXAUEHLZVAHUGVUSVXAUEUHVAUMVXKVURV
    AVXKUHVWTUEHLZUIVURVWTUEUHVDVXLVUQVXLUHUVCUEHLZUHVWSUEHLZJVUQUVCVWSUEUHUJVXMUVCVXNVUPUVCUEUHUOUE
    VAUHDVIVGURVJURUTURURVJURVGURURVJURVFVVBVUHUHVVAVUGVVAWOUEUHGZUFZUEHZUGZUXNYDUFZUEHUGZMVUOLZJZUI
    ZMHZUGZUIZJZVUGVUNVXRVUTVYFVXRVUNVXPVUMUEVAVAVXQLVVTVAVXOUEHLZUFVUMWOVXOUEVAUNVVTVUKVYHVULVWBUEV
    AUHUPUSURVFVLVUSVYEVUSUXNYGUFZUEHZUGZVUPJZUIZVAHUGZVYEVURVYMVAVUQVYLUVCVYKVUPVUPVYKUVCVYIUVBUEMM
    VYJLMUYDLZMYHLZUFUVBUXNYGUEMUNVYOWSVYPUVAUEMCVEUEMVAUPUSURVFVLVUPVKVGVJUTVYEVYNVYCVYMMVAVAVYDLVA
    VYBMHLZUIVYMVYBMVAVDVYQVYLVYQVAVXTMHLZVAVYAMHLZJVYLVXTVYAMVAUJVYRVYKVYSVUPVYRVAVXSMHLZUEHUGVYKVX
    SMVAUEUMVYTVYIUEVYTVAUXNMHLZVAYELZUFVYIUXNYDMVAUNWUAUXNWUBYGUXNMVAUOMVAUEUQUSURUTURMVAVUOVEVGURV
    JURVFVLURVJVGVUGVYGVUGUHVUCVAHLZUHVUDVAHLZJVYGVUCVUDVAUHUJWUCVXRWUDVYFWUCUHWOUEVUBLZUFZUEHUGZVAH
    LZVXRVUCWUGVAUHUEBVUBUKULWUHUHWUFVAHLZUEHUGVXRWUFVAUHUEUMWUIVXPUEWUIUHWOVAHLZUHWUEVAHLZUFVXPWOWU
    EVAUHUNWUJWOWUKVXOWOVAUHUOWUKUHYGVAHLVXOWUEYGVAUHMUEVAUPULVAUHUEUQURUSURUTURURWUDUHVXTMVADKLZJZU
    IZMHUGZUIZVAHLZVYFVUDWUPVAUHVUDVACVULVAHZIZVVFJUHHZOZUEHLZWUPUYSWVAUEVAVACUYRUHVBULWVBVAMWUTLZUI
    ZMHUGZUIZUEHLZWUPWVAWVFUEVAMWUTVCULWVGVAWVEUEHLZUIWUPWVEUEVAVDWVHWUOWVHVAWVDUEHLZMHUGWUOWVDUEVAM
    UMWVIWUNMWVIVAWVCUEHLZUIWUNWVCUEVAVDWVJWUMWVJVAVXTMUYRLZJZUEHLZWUMWVCWVLUEVAWVCMWUSUHHLZMVXFLZJW
    VLWUSVVFUHMUJWVNVXTWVOWVKWVNMUXNUEWURLZUFZUEHUGZUHHLZVXTWUSWVRUHMUECWURUKULWVSMWVQUHHLZUEHUGVXTW
    VQUHMUEUMWVTVXSUEWVTMUXNUHHLZMWVPUHHLZUFVXSUXNWVPUHMUNWWAUXNWWBYDUXNUHMUOWWBMVXOUHHLYDWVPVXOUHMV
    AUEUHUPULUHMUEUQURUSURUTURURUHMUYRVEVGURULWVMVAVXTUEHLZVAWVKUEHLZJWUMVXTWVKUEVAUJWWCVXTWWDWULVXS
    UEVAVHUEMVADVIVGURURVJURUTURVJURURURULWUQUHWUOVAHLZUIVYFWUOVAUHVDWWEVYEWWEUHWUNVAHLZMHUGVYEWUNVA
    UHMUMWWFVYCMWWFUHWUMVAHLZUIVYCWUMVAUHVDWWGVYBWWGUHVXTVAHLZUHWULVAHLZJVYBVXTWULVAUHUJWWHVXTWWIVYA
    VXTVAUHUOVAMUHDVIVGURVJURUTURVJURURVGURVLURVJUTURVJVUFVUJUHVUEVCVLURVUAVUFMBUYTVAVBVLURWIVUAUEBC
    DVOVLURURVMVN $.
$}

$( ded-desc2: the use of f{(ix)(ph x), (ix)(ps x)}. $)
${
  $d h vb $.
  $d h vc $.
  $d i j $.
  $d i ph $.
  $d i ph2 $.
  $d i ps $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i vb $.
  $d i x $.
  $d j ph2 $.
  $d j ps $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph vc $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 vb $.
  $d ph2 vc $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps vb $.
  $d ps vc $.
  $d q vb $.
  $d q vc $.
  $d t u $.
  $d t v $.
  $d t vb $.
  $d t x $.
  $d u v $.
  $d v vb $.
  $d v x $.
  $d vb vc $.
  $d vb x $.
  $d vc x $.
  ded-desc2.1 $e |- ( h -> ( desc2 ph ps ph2 ) ) $.
  ded-desc2.2 $e |- ( ( h /\ ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( fiff ps ( \ x . ( x = vc ) ) ) ) /\ ( ( ph2 vb ) vc ) ) ) -> q ) $.
  ded-desc2 $p |- ( h -> q ) $=
    ( v.i wident tlam wfiff tap2 wdesc wa wdesc2 wi wex cv-refl df-desc2 v.v v.u wap df-desc
    v.t wn wall df-ex wb bt-and0 df-fiff cv-red0 bt-iff0 cv-bap0 bt-ident-l cv-trans cv-iff
    cv-cbv0 cv-ball00 cv-bvac0 bt-ident-r cv-all0 cv-bneg0 cv-and cv-bsh0 cv-bap2a cv-neg v.j
    cv-sym cv-imp cv-mp t3_27 qsyl t3_26 t3_3 ax-mp qcomp ded-mp ded-desc ded-ex )
    ABGDCKLCMZNZEKFOZPZQKMZBDEFRZSBWGTZSIBBWHWIBUAZWHDWFKMZPZWIKDEFUBWLDUCUDLUCMZNZUDWKUEZQUDMZTZWIU
    CDWKUDUFWQUGWPUEZUHZUGMUIZUHZWIUGWPUJXAUGWGUEZUHZUGMUIZUHZWIWTXDWSXCUGWRXBWRKDUEZKUGLZUKZKMUIZKE
    UEZKUCLZUKZKMZUIZUCUGFOZUEZQZUHZUCMUIZUHZQZXBWRUGWNUDMUEZUGWOUDMUEZQYAWNWOUDUGULYBXIYCXTYBUGUGDU
    EZUGWMUEZUKZUGMZUIZUDMUEZXIWNYHUDUGUGDWMUMUNYIUGXFKUDLZUKZKMUIZUDMUEZXIYHYLUDUGYFYKUGKKYGUEKYDUG
    MUEZKYEUGMUEZUKYKYDYEUGKUOYNXFYOYJUGKDUPYOKUGUDLZUGMUEYJYEYPUGKUCUGUDUQUNUGKUDUQURZUSURUTUNYMUGY
    KUDMUEZKMUIXIYKUDUGKVAYRXHKYRUGXFUDMUEZUGYJUDMUEZUKXHXFYJUDUGUOYSXFYTXGXFUDUGVBUDUGKVCZUSURVDURU
    RURYCUGXJXGUKZKMUIZUGUDFOZUEZQZUHZUGMZUIZUHZUDMUEZXTWOUUJUDUGWOUDEWMNZUDWEUEZQUDMZTZKMZUEZUUJWFU
    UOKUDUCEWEUDUFZUNUUQUDUGUUNUEZUHZUGMZUIZUHZKMZUEZUUJUUOUVCKUDUGUUNUJZUNUVEUDUVBKMZUEZUHUUJUVBKUD
    VEUVHUUIUVHUDUUTKMZUEZUGMUIUUIUUTKUDUGVAUVJUUGUGUVJUDUUSKMZUEZUHUUGUUSKUDVEUVLUUFUVLUDUUCUGWEUEZ
    QZKMZUEZUUFUUSUVNKUDUUSUGUULUDMUEZUGUUMUDMUEZQUVNUULUUMUDUGULUVQUUCUVRUVMUVQUGUGEUEZYEUKZUGMZUIZ
    UDMUEZUUCUULUWBUDUGUGEWMUMUNUWCUGXJYJUKZKMUIZUDMUEZUUCUWBUWEUDUGUVTUWDUGKKUWAUEKUVSUGMUEZYOUKUWD
    UVSYEUGKUOUWGXJYOYJUGKEUPYQUSURUTUNUWFUGUWDUDMUEZKMUIUUCUWDUDUGKVAUWHUUBKUWHUGXJUDMUEZYTUKUUBXJY
    JUDUGUOUWIXJYTXGXJUDUGVBUUAUSURVDURURURUDUGWEUPVFURZUNUVPUDUUCKMZUEZUDUVMKMZUEZQUUFUUCUVMKUDULUW
    LUUCUWNUUEUUBKUDVGKUGUDFVHVFURURVIURVDURVIURURURUNUUKUGUUIUDMUEZUHXTUUIUDUGVEUWOXSUWOUGXNUCUUDUE
    ZQZUHZUCMUIZUDMUEZXSUUIUWSUDUGUUGUWRUGUCUCUUHUEUCUUFUGMUEZUHUWRUUFUGUCVEUXAUWQUXAUCUUCUGMZUEZUCU
    UEUGMUEZQUWQUUCUUEUGUCULUXCXNUXDUWPUXCUCUUBUGMZUEZKMUIXNUUBUGUCKVAUXFXLKUXFUCXJUGMZUEZUCXGUGMZUE
    ZUKXLXJXGUGUCUOUXHXJUXJXKXJUGUCVBUGUCKVCUSURVDURZUGUCUUDUPVFURVIURUTUNUWTUGUWRUDMUEZUCMUIXSUWRUD
    UGUCVAUXLXRUCUXLUGUWQUDMUEZUHXRUWQUDUGVEUXMXQUXMUGXNUDMUEZUGUWPUDMUEZQXQXNUWPUDUGULUXNXNUXOXPXNU
    DUGVBUDUCUGFVHVFURVIURVDURURVIURURVFURYAUCDUEZUCUGLZUKZUCMZUIZXJKVJLZUKZKMUIZVJXOUEZQZUHZVJMZUIZ
    UHZQZXBXIUXTXTUYIUXTXIUXRXHUCKKUXSUEKUXPUCMUEZKUXQUCMUEZUKXHUXPUXQUCKUOUYKXFUYLXGUCKDUPUCKUGUQUS
    URUTVKXSUYHUYHXSUYFXRVJUCUCUYGUEUCUYEVJMUEZUHXRUYEVJUCVEUYMXQUYMUCUYCVJMUEZUCUYDVJMUEZQXQUYCUYDV
    JUCULUYNXNUYOXPUYNUCUYBVJMUEZKMUIXNUYBVJUCKVAUYPXLKUYPUCXJVJMUEZUCUYAVJMUEZUKXLXJUYAVJUCUOUYQXJU
    YRXKXJVJUCVBVJUCKVCUSURVDURVJUCXOUPVFURVIURUTVKVIVFXBUYJXBUGWDKMZUEZUGWKUEZQUYJWDWFKUGULUYTUXTVU
    AUYIUYTUGUXPUCWCUEZUKZUCMUIZKMZUEZUXTWDVUDKUGUCDWCUMZUNVUFUGVUCKMZUEZUCMUIUXTVUCKUGUCVAVUIUXRUCV
    UIUGUXPKMZUEZUGVUBKMZUEZUKUXRUXPVUBKUGUOVUKUXPVUMUXQUXPKUGVBVUMUGUCKLZKMZUEUXQVUBVUNKUGCUCKUQZUN
    KUGUCVCURUSURVDURURVUAUGUUPUEZUYIWFUUOKUGUURUNVUQUGUVDUEZUYIUUOUVCKUGUVFUNVURUGUVGUEZUHUYIUVBKUG
    VEVUSUYHVUSUGUYCVJWEUEZQZUHZVJMUIZKMUEZUYHUVBVVCKUGUUTVVBUGVJVJUVAUEVJUUSUGMUEZUHVVBUUSUGVJVEVVE
    VVAVVEVJUVNUGMUEZVVAUUSUVNUGVJUWJUNVVFVJUXBUEZVJUVMUGMUEZQVVAUUCUVMUGVJULVVGUYCVVHVUTVVGVJUXEUEZ
    KMUIUYCUUBUGVJKVAVVIUYBKVVIVJUXGUEZVJUXIUEZUKUYBXJXGUGVJUOVVJXJVVKUYAXJUGVJVBUGVJKVCUSURVDURUGVJ
    WEUPVFURURVIURUTUNVVDUGVVBKMUEZVJMUIUYHVVBKUGVJVAVVLUYFVJVVLUGVVAKMUEZUHUYFVVAKUGVEVVMUYEVVMUGUY
    CKMUEZUGVUTKMUEZQUYEUYCVUTKUGULVVNUYCVVOUYDUYBKUGVGKVJUGFVHVFURVIURVDURURVIURURURVFURVKURURVIVDV
    IWIXEUGWGUJVKURURURURVLVMBDCGLCMZNZEGFOZPZQZQZASBGWGUEZQZASAVWACEVVRHVWAVVTVVSBVVTVNZVVQVVSVNVOV
    VQECHLCMNZQZHVVRUEZQZAVWAVWEVWGQZQZVWJVWAVWHASZVWAVWIVPZVWABVWKBVVTVPBVWHQASBVWKSJBVWHAVQVRVOVOV
    WJVWFVWGVWJVVQVWEVWJVWAVVQVWLVWAVVTVVQVWDVVQVVSVPVOVOVWJVWIVWEVWAVWIVNZVWEVWGVPVOVSVWJVWIVWGVWMV
    WEVWGVNVOVSVTWAVWAVWCAABBVVTVWBWJVVTUXPUCGLZUKZUCMUIZUUCUGVVRUEZQZUHZUGMZUIZUHZQZVWBVVQVWPVVSVXB
    VVQUXPUCVVPUEZUKZUCMUIVWPUCDVVPUMVXEVWOUCUXPUXPVXDVWNUXPUACUCGUQUSVDURVVSEUGKLUGMZNZKVVRUEZQKMZT
    ZVXBUGEVVRKUFVXJUCVXIUEZUHZUCMUIZUHVXBUCVXIUJVXMVXAVXMXNUCVVRUEZQZUHZUCMUIZVXAVXLVXPUCVXKVXOVXKU
    DEUEZUDUCLZUKZUDMUIZVXNQZVXOVXKUCVXGKMUEZUCVXHKMUEZQVYBVXGVXHKUCULVYCVYAVYDVXNVYCUCUCEUEZUCVXFUE
    ZUKZUCMZUIZKMUEZVYAVXGVYIKUCUCEVXFUMUNVYJUCVXRUDKLZUKZUDMUIZKMUEZVYAVYIVYMKUCVYGVYLUCUDUDVYHUEUD
    VYEUCMUEZUDVYFUCMUEZUKVYLVYEVYFUCUDUOVYOVXRVYPVYKUCUDEUPVYPUDVUNUCMUEVYKVYFVUNUCUDUGUCKUQUNUCUDK
    UQURUSURUTUNVYNUCVYLKMUEZUDMUIVYAVYLKUCUDVAVYQVXTUDVYQUCVXRKMUEZUCVYKKMUEZUKVXTVXRVYKKUCUOVYRVXR
    VYSVXSVXRKUCVBKUCUDVCUSURVDURURURKUCVVRUPVFURVYAXNVXNVXNXNVYAXLVXTKUDUDXMUEUDXJKMUEZUDXKKMUEZUKV
    XTXJXKKUDUOVYTVXRWUAVXSKUDEUPKUDUCUQUSURUTVKVXNUAVFURVIVDVXAVXQVWSVXPUGUCUCVWTUEUCVWRUGMUEZUHVXP
    VWRUGUCVEWUBVXOWUBUXCUCVWQUGMUEZQVXOUUCVWQUGUCULUXCXNWUCVXNUXKUGUCVVRUPVFURVIURUTVKURVIURURVFVWB
    VXCVWBGUYSUEZGWKUEZQVXCWDWFKGULWUDVWPWUEVXBWUDGVUEUEZVWPWDVUDKGVUGUNWUFGVUHUEZUCMUIVWPVUCKGUCVAW
    UGVWOUCWUGGVUJUEZGVULUEZUKVWOUXPVUBKGUOWUHUXPWUIVWNUXPKGVBWUIGVUOUEVWNVUBVUNKGVUPUNKGUCVCURUSURV
    DURURWUEGUUPUEZVXBWFUUOKGUURUNWUJGUVDUEZVXBUUOUVCKGUVFUNWUKGUVGUEZUHVXBUVBKGVEWULVXAWULGUVIUEZUG
    MUIVXAUUTKGUGVAWUMVWSUGWUMGUVKUEZUHVWSUUSKGVEWUNVWRWUNGUVOUEZVWRUUSUVNKGUWJUNWUOGUWKUEZGUWMUEZQV
    WRUUCUVMKGULWUPUUCWUQVWQUUBKGVGKUGGFVHVFURURVIURVDURVIURURURVFURVKURVFAUAVLVMWB $.
$}

$( desceq-from: (ix)(ph x) = (ix)(ps x) from ph x . <->_x . x = b and ps x . <->_x . x = b. $)
${
  $d vb x $.
  $d vb z $.
  $d y z $.
  desceq-from $p |- ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( fiff ps ( \ x . ( x = vb ) ) ) ) -> ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) ) $=
    ( wident tlam wfiff wa tlam2 wdesc2 t2_08 t3_26 qsyl t3_27 qcomp q13_15 ded-a tap2 wap wi
    desc2-from cv-refl cv-bl2 bt-ident-l cv-red0 bt-ident-r cv-trans cv-and cv-imp cv-mp )
    DAFGAHZIZEUMIZJZUPFFGZJZDEBBCGZCHKZLZUPUPUQUPUNUOUPUPUNUPMZUNUONOUPUPUOVBUNUOPOQUQUPFRSQUPFFUTTU
    AZJZVAUBURVAUBADEUTFFUCVDURVAVAUPUPVCUQUPUDVCFFUSBHUAZCHUAZUQUSBCFFUEVFFFCGZCHUAUQVEVGCFBFCUFUGC
    FFUHUIUIUJVAUDUKULO $.
$}

$( desceq-to: from (ix)(ph x) = (ix)(ps x), a b such that ph x . <->_x . x = b and ps x . <->_x . x = b. $)
${
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m v $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps $.
  $d n vb $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph v $.
  $d ph vb $.
  $d ps v $.
  $d ps vb $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d y z $.
  desceq-to $p |- ( ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) -> ( ex ( \ vb . ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( fiff ps ( \ x . ( x = vb ) ) ) ) ) ) ) $=
    ( wident tlam wfiff wa wex tlam2 wdesc2 v.m v.n t2_08 wi tap2 wap t3_27 t3_26 qsyl wb
    q13_16 ded-a ded-iff qcomp only-ident q9_1 v.v wall bt-and0 df-fiff cv-red0 cv-ball00
    bt-iff0 cv-bvac0 bt-ident-l bt-ident-r cv-trans cv-iff cv-all0 cv-and cv-refl cv-sym cv-imp
    cv-mp cv-bl2 ded-desc2 )
    DAFGAHZIZEVJIZJFHZKZDEBBCGZCHLZMZADEVPNOVQPVQDANGAHZIZEAOGAHIZJZNOGZJZJZVNQVQWAONVPRSZJZJZVNQWDV
    SEVRIZJZVNWDVSWHWDWAVSWDWCWAVQWCTZWAWBUAUBZVSVTUAUBWDVTONGZJWHWDVTWLWDWAVTWKVSVTTUBWBWLWDWBWLUCW
    DNOUDUEWDWCWBWJWAWBTUBUFUGAEONUHUBUGNVMSZVNQWIVNQNVMUIWMWIVNVNWMUJDSZUJNGZUCZUJHUKZUJESZWOUCZUJH
    UKZJZWIWMNVKFHSZNVLFHSZJXAVKVLFNULXBWQXCWTXBNWNUJVJSZUCZUJHUKZFHSZWQVKXFFNUJDVJUMUNXGNXEFHSZUJHU
    KWQXEFNUJUOXHWPUJXHNWNFHSZNXDFHSZUCWPWNXDFNUPXIWNXJWOWNFNUQXJNUJFGZFHSWOXDXKFNAUJFURUNFNUJUSUTZV
    AUTVBUTUTXCNWRXDUCZUJHUKZFHSZWTVLXNFNUJEVJUMUNXONXMFHSZUJHUKWTXMFNUJUOXPWSUJXPNWRFHSZXJUCWSWRXDF
    NUPXQWRXJWOWRFNUQXLVAUTVBUTUTVCUTWQVSWTWHWQWNUJVRSZUCZUJHUKZVSWPXSUJWNWNWOXRWNVDXRWOAUJNURVEZVAV
    BVSXTUJDVRUMVEUTWTWRXRUCZUJHUKZWHWSYBUJWRWRWOXRWRVDYAVAVBWHYCUJEVRUMVEUTVCUTVNVDZVFVGUBWDWGVNVNV
    QVQWCWFVQVDWAWAWBWEWAVDWBONVOBHSZCHSZWEYFWBYFONCGZCHSWBYEYGCOBNCURUNCONUSUTVEWEYFVOBCNOVHVEUTVCV
    CYDVFVGVI $.
$}

$( q14_111: PM *14.111, Vol. I (1910) p. 184: |- :. [(ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)} . <-> : (Eb, c) : ph x . <->_x . x = b : ps x . <->_x . x = c : f(b, c). f(x, y) is ( ( ph2 x ) y ). The left side is what *14.04 puts for the printed one: (ix)(ps x) has the larger scope. PM's b and c are the variables vb and vc, since b and c are formula variables in the file. $)
${
  $d i j $.
  $d i m $.
  $d i ph $.
  $d i ph2 $.
  $d i ps $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i vb $.
  $d i vc $.
  $d i x $.
  $d j m $.
  $d j n $.
  $d j o $.
  $d j ph $.
  $d j ph2 $.
  $d j ps $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j vb $.
  $d j vc $.
  $d j x $.
  $d m n $.
  $d m ph $.
  $d m ph2 $.
  $d m ps $.
  $d m v $.
  $d m vb $.
  $d m vc $.
  $d m x $.
  $d m y $.
  $d n o $.
  $d n ph $.
  $d n ph2 $.
  $d n ps $.
  $d n v $.
  $d n vb $.
  $d n vc $.
  $d n x $.
  $d n y $.
  $d o ph $.
  $d o ph2 $.
  $d o ps $.
  $d o u $.
  $d o v $.
  $d o x $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph vc $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 vb $.
  $d ph2 vc $.
  $d ph2 x $.
  $d ph2 y $.
  $d ps t $.
  $d ps u $.
  $d ps v $.
  $d ps vb $.
  $d ps vc $.
  $d t u $.
  $d t v $.
  $d u v $.
  $d u vb $.
  $d u vc $.
  $d u x $.
  $d v vb $.
  $d v vc $.
  $d v x $.
  $d vb vc $.
  $d vb x $.
  $d vc x $.
  $d x y $.
  q14_111 $p |- ( ( desc2 ps ph ( \ y . ( \ x . ( ( ph2 x ) y ) ) ) ) <-> ( ex2 ( \ vb . ( \ vc . ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( fiff ps ( \ x . ( x = vc ) ) ) ) /\ ( ( ph2 vb ) vc ) ) ) ) ) ) $=
    ( tap2 wap tlam tlam2 wdesc2 wident wfiff wa wex2 v.m v.n t2_08 v.i v.j wex wi v.o t3_27
    t3_26 qsyl qcomp q9_1 v.v wb wall bt-and0 cv-bvac0 df-fiff cv-red0 cv-ball00 bt-iff0
    bt-ident-l bt-ident-r cv-trans cv-iff cv-all0 cv-and cv-bap0 cv-refl cv-sym cv-imp cv-mp wn
    df-ex v.u cv-bneg0 cv-cbv0 cv-neg cv-bap2a cv-bl2 v.t cv-bsh0 df-ex2 ded-desc2 desc2-from
    ded-ex qiffI )
    DCBBAEHZIZAJKZLZFCAFMAJZNZDAGMAJZNZOZGFEHIZOZGJKZPZWQWHADCWGQRWHSWHDAQMAJZNZCARMAJZNZOZQREHZIZOZ
    OZCATMAJZNZDAUAMAJZNZOZUATEHZIZOZUAJZUBZTJZUBZUCWHXBRQWGHIZOZOZWQUCXFXAXJOZUAXCIZOUAJZUBZXRXFXAD
    AUDMAJZNZOZUDXCIZOUDJZUBZUCXFYEUCXFXAWSOZXDOZYKXFYLXDXFXAWSXFXBXAXFXEXBWHXEUEZXBXDUFUGZWSXAUEUGX
    FXBWSYOWSXAUFUGUHXFXEXDYNXBXDUEUGUHQYJIZYKUCYMYKUCQYJUIYPYMYKYKYPXAUJDIZUJQMZUKZUJJULZOZXDOZYMYP
    QYHUDJZIZQYIUDJZIZOUUBYHYIUDQUMUUDUUAUUFXDUUDQXAUDJZIZQYGUDJZIZOUUAXAYGUDQUMUUHXAUUJYTXAUDQUNUUJ
    QYQUJYFIZUKZUJJULZUDJZIZYTYGUUMUDQUJDYFUOZUPUUOQUULUDJZIZUJJULYTUULUDQUJUQUURYSUJUURQYQUDJZIZQUU
    KUDJZIZUKYSYQUUKUDQURUUTYQUVBYRYQUDQUNUVBQUJUDMZUDJZIYRUUKUVCUDQAUJUDUSZUPUDQUJUTVAVBVAVCVAVAVDV
    AUDQXCVEVDVAUUAYLXDXDXAXAYTWSXAVFYTYQUJWRIZUKZUJJULZWSYSUVGUJYQYQYRUVFYQVFZUVFYRAUJQUSZVGVBVCWSU
    VHUJDWRUOVGVAVDXDVFVDVAYKVFVHVIUGXFXFYKYEXFVFYKUAYJIZVJZUAJZULZVJZYEUAYJVKUVOUDYDIZVJZUDJZULZVJZ
    YEUVNUVSUVNXAVLDIZVLUJMZUKZVLJZULZOZUJXCIZOZVJZUJJULZUVSUVLUWIUAUJUJUVMIUJUVKUAJIZVJUWIUVKUAUJVM
    UWKUWHUWKUJXAYQUJUAMZUKZUJJZULZOZYCOZUAJIZUWHUVKUWQUAUJUVKUAUUCIZUAUUEIZOUWQYHYIUDUAUMUWSUWPUWTY
    CUWSUAUUGIZUAUUIIZOUWPXAYGUDUAUMUXAXAUXBUWOXAUDUAUNUXBUAUUNIZUWOYGUUMUDUAUUPUPUXCUAUUQIZUJJULUWO
    UULUDUAUJUQUXDUWMUJUXDUAUUSIZUAUVAIZUKUWMYQUUKUDUAURUXEYQUXFUWLYQUDUAUNUXFUAUVDIUWLUUKUVCUDUAUVE
    UPUDUAUJUTVAVBVAVCVAVAVDVAUDUAXCVEVDVAUPUWRUJUWPUAJIZUJYCUAJZIZOUWHUWPYCUAUJUMUXGUWFUXIUWGUXGUJX
    AUAJZIZUJUWOUAJIZOUWFXAUWOUAUJUMUXKXAUXLUWEXAUAUJUNZUXLUJUWAVLUAMZUKZVLJULZUAJIZUWEUWOUXPUAUJUWM
    UXOUJVLVLUWNIVLYQUJJZIZVLUWLUJJIZUKUXOYQUWLUJVLURUXSUWAUXTUXNUJVLDVEZUJVLUAUSZVBVAVNUPUXQUJUXOUA
    JIZVLJULUWEUXOUAUJVLUQUYCUWCVLUYCUJUWAUAJIZUJUXNUAJIZUKUWCUWAUXNUAUJURUYDUWAUYEUWBUWAUAUJUNUAUJV
    LUTVBVAVCVAZVAVDVAUAUJXCVEZVDVAVAVOVAVNUVSUWJUVQUWIUDUJUJUVRIUJUVPUDJIZVJUWIUVPUDUJVMUYHUWHUYHUJ
    XAYQUVCUKZUJJZULZOZYIOZUDJIZUWHUVPUYMUDUJUVPUDYBUAJZIZUDUXHIZOUYMYBYCUAUDUMUYPUYLUYQYIUYPUDUXJIZ
    UDXJUAJZIZOUYLXAXJUAUDUMUYRXAUYTUYKXAUAUDUNUYTUDYQUJXIIZUKZUJJZULZUAJZIZUYKXJVUDUAUDUJDXIUOZUPVU
    FUDVUBUAJZIZUJJULUYKVUBUAUDUJUQVUIUYIUJVUIUDYQUAJZIZUDVUAUAJZIZUKUYIYQVUAUAUDURVUKYQVUMUVCYQUAUD
    UNVUMUDUWLUAJZIUVCVUAUWLUAUDAUJUAUSZUPUAUDUJUTVAVBVAVCVAVAVDVAUAUDXCVEVDVAUPUYNUJUYLUDJIZUJUUEIZ
    OUWHUYLYIUDUJUMVUPUWFVUQUWGVUPUJUUGIZUJUYKUDJIZOUWFXAUYKUDUJUMVURXAVUSUWEXAUDUJUNVUSUJUWAVLUDMZU
    KZVLJULZUDJIZUWEUYKVVBUDUJUYIVVAUJVLVLUYJIUXSVLUVCUJJIZUKVVAYQUVCUJVLURUXSUWAVVDVUTUYAUJVLUDUSVB
    VAVNUPVVCUJVVAUDJIZVLJULUWEVVAUDUJVLUQVVEUWCVLVVEUJUWAUDJIZUJVUTUDJIZUKUWCUWAVUTUDUJURVVFUWAVVGU
    WBUWAUDUJUNUDUJVLUTVBVAVCVAVAVDVAUDUJXCVEVDVAVAVOVAVNVGVAVOYEUVTUDYDVKVGVAVAVHVIRXQIZXRUCYEXRUCR
    XQUIVVHYEXRXRVVHUJCIZUJRMZUKZUJJULZUWEOZUWGOZVJZUJJULZVJZYEVVHRUJXOIZVJZUJJZULZVJZTJZIZVVQXPVWBT
    RUJXOVKZUPVWDRVWATJZIZVJVVQVWATRVMVWGVVPVWGRVVSTJZIZUJJULVVPVVSTRUJUQVWIVVOUJVWIRVVRTJZIZVJVVOVV
    RTRVMVWKVVNVWKRXHUWEOZUJXLIZOZTJZIZVVNVVRVWNTRVVRUJXKUAJIZUJXMUAJIZOVWNXKXMUAUJUMVWQVWLVWRVWMVWQ
    UJXHUAJIZUJUYSIZOVWLXHXJUAUJUMVWSXHVWTUWEXHUAUJUNVWTUJVUEIZUWEXJVUDUAUJVUGUPVXAUXQUWEVUDUXPUAUJV
    UBUXOUJVLVLVUCIUXSVLVUAUJJIZUKUXOYQVUAUJVLURUXSUWAVXBUXNUYAVXBUXTUXNVUAUWLUJVLVUOUPUYBVAVBVAVNUP
    UYFVAVAZVDVAUAUJXLVEVDVAZUPVWPRVWLTJZIZRVWMTJZIZOVVNVWLVWMTRUMVXFVVMVXHUWGVXFRXHTJZIZRUWETJZIZOV
    VMXHUWETRUMVXJVVLVXLUWEVXJRVVIUJXGIZUKZUJJZULZTJZIZVVLXHVXPTRUJCXGUOZUPVXRRVXNTJZIZUJJULVVLVXNTR
    UJUQVYAVVKUJVYARVVITJZIZRVXMTJZIZUKVVKVVIVXMTRURVYCVVIVYEVVJVVITRUNVYERUJTMZTJZIVVJVXMVYFTRAUJTU
    SZUPTRUJUTVAVBVAVCVAVAUWETRUNVDVATUJREVPVDVAVAVOVAVCVAVOVAVAVVQUJYDIZVJZUJJULZVJZYEVVPVYKVVOVYJU
    JVVNVYIVVNUWHVYIVVMUWFUWGUWGVVLXAUWEUWEVVLVVIUJWTIZUKZUJJULZXAVVKVYNUJVVIVVIVVJVYMVVIVFZVYMVVJAU
    JRUSZVGVBVCXAVYOUJCWTUOVGVAUWEVFZVDUWGVFVDVYIUWHVYIUJUYOIZUXIOUWHYBYCUAUJUMVYSUWFUXIUWGVYSUXKVWT
    OUWFXAXJUAUJUMUXKXAVWTUWEUXMVXCVDVAUYGVDVAVGVAVOVCVOYEVYLUJYDVKVGVAVAXRVFVHVIUGXFYAXRWQWHWHXEXTW
    HVFZXBXBXDXSXBVFXDRQWFBJZIZAJIZXSWUCXDWUCRQWEIZAJIXDWUBWUDARBQWEVEUPAQREVPVAVGXSWUCWFBAQRVQVGVAV
    DVDXRUJXQIZVJZUJJZULZVJZWQUJXQVKZWUITUJWPHIZTJZUBZUJJZUBZWQWUIUAWUNIZVJZUAJZULZVJZWUOWUHWUSWUHVV
    IUJVLMZUKZUJJZULZYQUJVRMZUKZUJJULZOZVRVLEHZIZOZVJZVRJZULZVJZVJZVLJULZWUSWUHVRCIZVRVLMZUKZVRJULZV
    RDIZVRTMZUKZVRJULZOZTWVIIZOZVJZTJULZVJZVJZVLJULWVQWUFWWLUJVLVLWUGIVLWUEUJJIZVJWWLWUEUJVLVMWWMWWK
    WWMVLVLCIZUWBUKZVLJZULZWWBWVSUKZVRJULZOZVLUJEHZIZOZVJZVLJZULZVJZUJJIZWWKWUEWXGUJVLWUEUJVWCIZWXGX
    PVWBTUJVWEUPWXIUJVWFIZVJWXGVWATUJVMWXJWXFWXJUJXHWWSOZVLXLIZOZVJZVLJULZTJIZWXFVWAWXOTUJVVSWXNUJVL
    VLVVTIVLVVRUJJIZVJWXNVVRUJVLVMWXQWXMWXQVLVWNUJJIZWXMVVRVWNUJVLVXDUPWXRVLVWLUJJIZVLVWMUJJIZOWXMVW
    LVWMUJVLUMWXSWXKWXTWXLWXSVLXHUJJIZVLUWEUJJIZOWXKXHUWEUJVLUMWYAXHWYBWWSXHUJVLUNWYBVLWWBVRUJMZUKZV
    RJULZUJJIZWWSUWEWYEUJVLUWCWYDVLVRVRUWDIVRUWAVLJIZVRUWBVLJIZUKWYDUWAUWBVLVRURWYGWWBWYHWYCVLVRDVEV
    LVRUJUSZVBVAVNUPWYFVLWYDUJJIZVRJULWWSWYDUJVLVRUQWYJWWRVRWYJVLWWBUJJIZVLWYCUJJIZUKWWRWWBWYCUJVLUR
    WYKWWBWYLWVSWWBUJVLUNUJVLVRUTZVBVAVCVAVAVDVAUJVLXLVEVDVAVAVOVAVNUPWXPUJWXNTJIZVLJULWXFWXNTUJVLUQ
    WYNWXDVLWYNUJWXMTJIZVJWXDWXMTUJVMWYOWXCWYOUJWXKTJIZUJWXLTJIZOWXCWXKWXLTUJUMWYPWWTWYQWXBWYPUJVXII
    ZUJWWSTJIZOWWTXHWWSTUJUMWYRWWQWYSWWSWYRUJVXQIZWWQXHVXPTUJVXSUPWYTUJWWNVLTMZUKZVLJULZTJIZWWQVXPXU
    CTUJVXNXUBUJVLVLVXOIVLVVIUJJZIZVLVXMUJJIZUKXUBVVIVXMUJVLURXUFWWNXUGXUAUJVLCVEZXUGVLVYFUJJZIXUAVX
    MVYFUJVLVYHUPUJVLTUSVAVBVAVNUPXUDUJXUBTJIZVLJULWWQXUBTUJVLUQXUJWWOVLXUJUJWWNTJIZUJXUATJIZUKWWOWW
    NXUATUJURXUKWWNXULUWBWWNTUJUNTUJVLUTVBVAVCVAVAVAWWSTUJUNVDVATVLUJEVPVDVAVOVAVCVAVAVOVAVAUPWXHVLW
    XFUJJIZVJWWKWXFUJVLVMXUMWWJXUMVLWWQWWEOZTWXAIZOZVJZTJULZUJJIZWWJWXFXURUJVLWXDXUQVLTTWXEITWXCVLJI
    ZVJXUQWXCVLTVMXUTXUPXUTTWWTVLJIZTWXBVLJIZOXUPWWTWXBVLTUMXVAXUNXVBXUOXVATWWQVLJIZTWWSVLJIZOXUNWWQ
    WWSVLTUMXVCWWQXVDWWEWWOVLTVSXVDTWWRVLJIZVRJULWWEWWRVLTVRUQXVEWWDVRXVETWWBVLJIZTWVSVLJIZUKWWDWWBW
    VSVLTURXVFWWBXVGWWCWWBVLTUNVLTVRUTVBVAVCVAVDVAVLTWXAVEVDVAVOVAVNUPXUSVLXUQUJJIZTJULWWJXUQUJVLTUQ
    XVHWWITXVHVLXUPUJJIZVJWWIXUPUJVLVMXVIWWHXVIVLXUNUJJIZVLXUOUJJIZOWWHXUNXUOUJVLUMXVJWWFXVKWWGXVJVL
    WWQUJJZIZVLWWEUJJIZOWWFWWQWWEUJVLUMXVMWWAXVNWWEXVMVLWVRWYCUKZVRJULZUJJIZWWAWWQXVPUJVLWWOXVOVLVRV
    RWWPIVRWWNVLJZIZWYHUKXVOWWNUWBVLVRURXVSWVRWYHWYCVLVRCVEWYIVBVAVNUPXVQVLXVOUJJIZVRJULWWAXVOUJVLVR
    UQXVTWVTVRXVTVLWVRUJJIZWYLUKWVTWVRWYCUJVLURXWAWVRWYLWVSWVRUJVLUNWYMVBVAVCVAVAWWEUJVLUNVDVAUJTVLE
    VPVDVAVOVAVCVAVAVOVAVAVOVAVNWWLWVPVLWWKWVOWWJWVNWWJWVDYQVYFUKZUJJZULZOZWWGOZVJZTJULZWVNWWIXWGTWW
    HXWFWWFXWEWWGWWGWWAWVDWWEXWDWVDWWAWVBWVTUJVRVRWVCIVRXUEIZVRWVAUJJIZUKWVTVVIWVAUJVRURXWIWVRXWJWVS
    UJVRCVEUJVRVLUSVBVAVNVGXWDWWEXWBWWDUJVRVRXWCIVRUXRIZVRXUIIZUKWWDYQVYFUJVRURXWKWWBXWLWWCUJVRDVEUJ
    VRTUSVBVAVNVGVDWWGVFVDVOVCWVNXWHWVLXWGVRTTWVMITWVKVRJIZVJXWGWVKVRTVMXWMXWFXWMTWVHVRJIZTWVJVRJIZO
    XWFWVHWVJVRTUMXWNXWEXWOWWGXWNTWVDVRJIZTWVGVRJIZOXWEWVDWVGVRTUMXWPWVDXWQXWDWVDVRTUNXWQTWVFVRJIZUJ
    JULXWDWVFVRTUJUQXWRXWBUJXWRTYQVRJIZTWVEVRJIZUKXWBYQWVEVRTURXWSYQXWTVYFYQVRTUNVRTUJUTVBVAVCVAVDVA
    VRTWVIVEVDVAVOVAVNVGVAVOVOVCVAWUSWVQWUQWVPUAVLVLWURIVLWUPUAJIZVJWVPWUPUAVLVMXXAWVOXXAVLWWNUXNUKZ
    VLJZULZYQWVAUKZUJJULZOZVLUAEHZIZOZVJZVLJZULZVJZUAJIZWVOWUPXXNUAVLWUPUAVLWULIZVJZVLJULZVJZUJJIZXX
    NWUMXXSUJUAVLWULVKUPXXTUAXXRUJJIZVJXXNXXRUJUAVMXYAXXMXYAUAXXQUJJIZVLJULXXMXXQUJUAVLUQXYBXXKVLXYB
    UAXXPUJJIZVJXXKXXPUJUAVMXYCXXJXYCUAWWQXXFOZWXBOZUJJIZXXJXXPXYEUJUAXXPVLTUJWOFJZIZGJIZTJIZXYEWUKX
    YITVLWOFGUJTVQUPXYJVLWWQXWDOZXUOOZTJIZXYEXYIXYLTVLXYITWWQWLOZGWXAIZOZGJIZXYLXYHXYPGTXYHUJWMFJZIZ
    UJWNFJZIZOXYPWMWNFUJUMXYSXYNYUAXYOXYSUJWJFJZIZUJWLFJZIZOXYNWJWLFUJUMYUCWWQYUEWLYUCUJVVIUJWIIZUKZ
    UJJZULZFJZIZWWQWJYUIFUJUJCWIUOZUPYUKUJWWNVLFMZUKZVLJULZFJIZWWQYUIYUOFUJYUGYUNUJVLVLYUHIXUFVLYUFU
    JJIZUKYUNVVIYUFUJVLURXUFWWNYUQYUMXUHYUQVLUJFMZUJJIYUMYUFYURUJVLAUJFUSZUPUJVLFUSVAVBVAVNUPYUPUJYU
    NFJIZVLJULWWQYUNFUJVLUQYUTWWOVLYUTUJWWNFJIZUJYUMFJIZUKWWOWWNYUMFUJURYVAWWNYVBUWBWWNFUJUNFUJVLUTV
    BVAVCVAVAVAWLFUJUNVDVAFGUJEVPVDVAUPXYQTXYNGJIZTXYOGJIZOXYLXYNXYOGTUMYVCXYKYVDXUOYVCTWWQGJIZTWLGJ
    ZIZOXYKWWQWLGTUMYVEWWQYVGXWDWWQGTUNYVGTYQUJWKIZUKZUJJULZGJZIZXWDWLYVJGTUJDWKUOZUPYVLTYVIGJZIZUJJ
    ULXWDYVIGTUJUQYVOXWBUJYVOTYQGJZIZTYVHGJZIZUKXWBYQYVHGTURYVQYQYVSVYFYQGTUNYVSTUJGMZGJZIVYFYVHYVTG
    TAUJGUSZUPGTUJUTVAVBVAVCVAVAVDVAGTWXAVEVDVAVAUPXYMVLXYKTJIZVLXUOTJIZOXYEXYKXUOTVLUMYWCXYDYWDWXBY
    WCVLWWQTJIZVLXWDTJIZOXYDWWQXWDTVLUMYWEWWQYWFXXFWWQTVLUNYWFVLXWBTJIZUJJULXXFXWBTVLUJUQYWGXXEUJYWG
    VLYQTJIZVLVYGIZUKXXEYQVYFTVLURYWHYQYWIWVAYQTVLUNTVLUJUTVBVAVCVAVDVATVLWXAVEVDVAVAVAUPXYFUAXYDUJJ
    IZUAWXBUJJIZOXXJXYDWXBUJUAUMYWJXXGYWKXXIYWJUAXVLIZUAXXFUJJIZOXXGWWQXXFUJUAUMYWLXXDYWMXXFYWLUAWWO
    UJJIZVLJULXXDWWOUJUAVLUQYWNXXBVLYWNUAWWNUJJIZUAUWBUJJIZUKXXBWWNUWBUJUAURYWOWWNYWPUXNWWNUJUAUNUJU
    AVLUTVBVAVCVAXXEUJUAVSVDVAUJVLUAEVPVDVAVAVOVAVCVAVOVAVAUPXXOVLXXMUAJIZVJWVOXXMUAVLVMYWQWVNYWQVLX
    XDWVGOZVRXXHIZOZVJZVRJULZUAJIZWVNXXMYXBUAVLXXKYXAVLVRVRXXLIVRXXJVLJIZVJYXAXXJVLVRVMYXDYWTYXDVRXX
    GVLJIZVRXXIVLJIZOYWTXXGXXIVLVRUMYXEYWRYXFYWSYXEVRXXDVLJIZVRXXFVLJIZOYWRXXDXXFVLVRUMYXGXXDYXHWVGX
    XBVLVRVSYXHVRXXEVLJIZUJJULWVGXXEVLVRUJUQYXIWVFUJYXIVRYQVLJIZVRWVAVLJIZUKWVFYQWVAVLVRURYXJYQYXKWV
    EYQVLVRUNVLVRUJUTVBVAVCVAVDVAVLVRXXHVEVDVAVOVAVNUPYXCVLYXAUAJIZVRJULWVNYXAUAVLVRUQYXLWVLVRYXLVLY
    WTUAJIZVJWVLYWTUAVLVMYXMWVKYXMVLYWRUAJIZVLYWSUAJIZOWVKYWRYWSUAVLUMYXNWVHYXOWVJYXNVLXXDUAJIZVLWVG
    UAJIZOWVHXXDWVGUAVLUMYXPWVDYXQWVGYXPVLVVIUWLUKZUJJULZUAJIZWVDXXDYXSUAVLXXBYXRVLUJUJXXCIUJXVRIZUJ
    UXNVLJIZUKYXRWWNUXNVLUJURYYAVVIYYBUWLVLUJCVEVLUJUAUSVBVAVNUPYXTVLYXRUAJIZUJJULWVDYXRUAVLUJUQYYCW
    VBUJYYCVLVVIUAJIZVLVUNIZUKWVBVVIUWLUAVLURYYDVVIYYEWVAVVIUAVLUNUAVLUJUTVBVAVCVAVAWVGUAVLUNVDVAUAV
    RVLEVPVDVAVOVAVCVAVAVOVAVAVOVAVNVGVAVOWUOWUTUAWUNVKVGVAWQWUOUJTWPVTVGVAVAVHVIWAWHWQQXQWQWQUCWQXR
    UCWQSWQWQWQXRWQVFZWQUATWPHIZUAJZUBZTJZUBZXRTUAWPVTYYKUJYYJIZVJZUJJULZVJZXRUJYYJVKYYOWUIXRYYNWUHY
    YMWUFUJYYLWUEYYIXPTUJYYIUJYYHIZVJZUJJULZVJZXPUJYYHVKYYSVWBXPYYRVWAYYQVVSUJYYPVVRYYGXNUAUJYYGUATX
    YGIZGJIZXNWOFGTUAVQUUUAVVIVYFUKZUJJULZUWOOZXMOZXNUUUAUAUUUCWLOZGXLIZOZGJIZUUUEYYTUUUHGUAYYTTXYRI
    ZTXYTIZOUUUHWMWNFTUMUUUJUUUFUUUKUUUGUUUJTYUBIZTYUDIZOUUUFWJWLFTUMUUULUUUCUUUMWLUUULTYUJIZUUUCWJY
    UIFTYULUPUUUNTYUGFJIZUJJULUUUCYUGFTUJUQUUUOUUUBUJUUUOTVVIFJIZTYUFFJIZUKUUUBVVIYUFFTURUUUPVVIUUUQ
    VYFVVIFTUNUUUQTYURFJIVYFYUFYURFTYUSUPFTUJUTVAVBVAVCVAVAWLFTUNVDVAFGTEVPVDVAUPUUUIUAUUUFGJIZUAUUU
    GGJIZOUUUEUUUFUUUGGUAUMUUURUUUDUUUSXMUUURUAUUUCGJIZUAYVFIZOUUUDUUUCWLGUAUMUUUTUUUCUUVAUWOUUUCGUA
    UNUUVAUAYVKIZUWOWLYVJGUAYVMUPUUVBUAYVNIZUJJULUWOYVIGUAUJUQUUVCUWMUJUUVCUAYVPIZUAYVRIZUKUWMYQYVHG
    UAURUUVDYQUUVEUWLYQGUAUNUUVEUAYWAIUWLYVHYVTGUAYWBUPGUAUJUTVAVBVAVCVAVAVDVAGUAXLVEVDVAVAUUUDXKXMX
    MUUUCXHUWOXJUUUCVXPXHUUUBVXNUJVVIVVIVYFVXMVYPVXMVYFVYHVGVBVCXHVXPVXSVGVAUWOVUDXJUWMVUBUJYQYQUWLV
    UAUVIVUAUWLVUOVGVBVCXJVUDVUGVGVAVDXMVFVDVAVAUPVOVCVOXPVWBVWEVGVAVAUPVOVCVOXRWUIWUJVGVAVAVAVHVIWQ
    CWRNZXJOZUAQEHZIZOUAJZUBZOZWHUCWQQXQIZOZWHUCWHUUVLRUUVJWQUUVKUEUUVLUUVFDWTNZOZRUUVHIZOZOZWHUCUUV
    LRUUVJIZOZWHUCUUVSUUVOUUVFOZUUVQOZWHUUVSUUWBUUVQUUVSUUVOUUVFUUVSUUVPUUVOUUVSUUVRUUVPUUVLUUVRUEZU
    UVPUUVQUFUGZUUVFUUVOUEUGUUVSUUVPUUVFUUWEUUVFUUVOUFUGUHUUVSUUVRUUVQUUWDUUVPUUVQUEUGUHUUWBQRWGHIZO
    ZWHUCUUWCWHUCADCWGRQWBUUWGUUWCWHWHUUWBUUWBUUWFUUVQUUWBVFUUWFQRWUAIZAJIZUUVQWFBARQVQUUWIQRWEIZAJI
    UUVQUUWHUUWJAQBRWEVEUPARQEVPVAVAVDVYTVHVIUGUUVSUUWAWHWHUUVLUUVLUUVRUUVTUUVLVFUUVRUUVFYQVVJUKZUJJ
    ULZOZUUVQOZUUVTUUVPUUWMUUVQUUVQUUVFUUVFUUVOUUWLUUVFVFUUVOYQVYMUKZUJJULUUWLUJDWTUOUUWOUUWKUJYQYQV
    YMVVJUVIVYQVBVCVAVDUUVQVFVDUUVTUUWNUUVTRUUVGUAJZIZRUUVIUAJZIZOUUWNUUVGUUVIUARUMUUWQUUWMUUWSUUVQU
    UWQRUUVFUAJZIZRUYSIZOUUWMUUVFXJUARUMUUXAUUVFUUXBUUWLUUVFUARUNUUXBRVUEIZUUWLXJVUDUARVUGUPUUXCRVUH
    IZUJJULUUWLVUBUARUJUQUUXDUUWKUJUUXDRVUJIZRVULIZUKUUWKYQVUAUARURUUXEYQUUXFVVJYQUARUNUUXFRVUNIVVJV
    UAUWLUARVUOUPUARUJUTVAVBVAVCVAVAVDVAUARUUVHVEVDVAVGVAVDVYTVHVIWCUUVLUUVNWHWHWQWQUUVKUUVMYYFUUVKV
    VIYRUKZUJJULZUWEOZUJUUVHIZOZVJZUJJULZVJZUUVMUUVKUJUUVJIZVJZUJJULZVJUUXNUJUUVJVKUUXQUUXMUUXPUUXLU
    JUUXOUUXKUUXOUUVFUWEOZUUXJOZUUXKUUXOUJUUWPIZUJUUWRIZOUUXSUUVGUUVIUAUJUMUUXTUUXRUUYAUUXJUUXTUJUUW
    TIZVWTOUUXRUUVFXJUAUJUMUUYBUUVFVWTUWEUUVFUAUJUNVXCVDVAUAUJUUVHVEVDVAUUXRUUXIUUXJUUXJUUVFUUXHUWEU
    WEUUVFVVIUVFUKZUJJULUUXHUJCWRUOUUYCUUXGUJVVIVVIUVFYRVYPUVJVBVCVAVYRVDUUXJVFVDVAVOVCVOVAUUVMUUXNU
    UVMQVWCIZUUXNXPVWBTQVWEUPUUYDQVWFIZVJUUXNVWATQVMUUYEUUXMUUYEQVWHIZUJJULUUXMVVSTQUJUQUUYFUUXLUJUU
    YFQVWJIZVJUUXLVVRTQVMUUYGUUXKUUYGQVWOIZUUXKVVRVWNTQVXDUPUUYHQVXEIZQVXGIZOUUXKVWLVWMTQUMUUYIUUXIU
    UYJUUXJUUYIQVXIIZQVXKIZOUUXIXHUWETQUMUUYKUUXHUUYLUWEUUYKQVXQIZUUXHXHVXPTQVXSUPUUYMQVXTIZUJJULUUX
    HVXNTQUJUQUUYNUUXGUJUUYNQVYBIZQVYDIZUKUUXGVVIVXMTQURUUYOVVIUUYPYRVVITQUNUUYPQVYGIYRVXMVYFTQVYHUP
    TQUJUTVAVBVAVCVAVAUWETQUNVDVATUJQEVPVDVAVAVOVAVCVAVOVAVAVGVAVDVYTVHVIWCWD $.
$}

$( q14_113: PM *14.113, Vol. I (1910) p. 184: |- : [(ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)} . <-> . f{(ix)(ph x), (ix)(ps x)}. f(x, y) is ( ( ph2 x ) y ). The left side is what *14.04 puts for the printed one. $)
${
  $d m n $.
  $d m ph $.
  $d m ph2 $.
  $d m ps $.
  $d m x $.
  $d m y $.
  $d n ph $.
  $d n ph2 $.
  $d n ps $.
  $d n x $.
  $d n y $.
  $d ph2 x $.
  $d ph2 y $.
  $d x y $.
  q14_113 $p |- ( ( desc2 ps ph ( \ y . ( \ x . ( ( ph2 x ) y ) ) ) ) <-> ( desc2 ph ps ph2 ) ) $=
    ( tap2 wap tlam tlam2 wdesc2 v.m v.n t2_08 wident wfiff wa wi t3_27 t3_26 qsyl qcomp
    desc2-from cv-refl cv-bap0 cv-red0 cv-bap2a cv-trans cv-sym cv-bl2 cv-and cv-imp cv-mp
    ded-desc2 qiffI )
    DCBBAEFZGZAHIZJZCDEJZUSURADCUQKLURMURDAKNAHZOZCALNAHZOZPZKLEFGZPZPZUSQURVDLKUQFGZPZPZUSQVGVCVAPZ
    VEPUSVGVKVEVGVCVAVGVDVCVGVFVDURVFRZVDVESTZVAVCRTVGVDVAVMVAVCSTUAVGVFVEVLVDVERTUAACDELKUBTVGVJUSU
    SURURVFVIURUCZVDVDVEVHVDUCVELKUPBHZGZAHGZVHVQVEVQLKUOGZAHGVEVPVRALBKUOUDUEAKLEUFUGUHVHVQUPBAKLUI
    UHUGUJUJUSUCUKULUMURUSACDEKLUSMUSCUTOZDVBOZPZLKEFGZPZPZVTVSPZWBPZURWDWEWBWDVTVSWDWAVTWDWCWAUSWCR
    ZWAWBSTZVSVTRTWDWAVSWHVSVTSTUAWDWCWBWGWAWBRTUAWEKLUQFGZPZURQWFURQADCUQLKUBWJWFURURWEWEWIWBWEUCWI
    KLVOGZAHGZWBUPBALKUIWLKLUOGZAHGWBWKWMAKBLUOUDUEALKEUFUGUGUJVNUKULTUMUN $.
$}

$( q14_12: PM *14.12, Vol. I (1910) p. 184: |- :. E!(ix)(ph x) . -> : ph x . ph y . ->_{x,y} . x = y. $)
${
  $d i j $.
  $d i k $.
  $d i m $.
  $d i n $.
  $d i ph $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j ph $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d k m $.
  $d k ph $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k x $.
  $d k y $.
  $d m n $.
  $d m o $.
  $d m ph $.
  $d m t $.
  $d m u $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d n o $.
  $d n ph $.
  $d o ph $.
  $d o x $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u x $.
  $d u y $.
  $d v x $.
  $d v y $.
  $d x y $.
  q14_12 $p |- ( ( descex ph ) -> ( fimp2 ( \ x . ( \ y . ( ( ph x ) /\ ( ph y ) ) ) ) ( \ x . ( \ y . ( x = y ) ) ) ) ) $=
    ( wdescex v.i wap v.j wa tlam tlam2 wident wfimp2 wi v.m v.n tap2 v.o t3_26 t2_08 qsyl
    wfiff wb t3_27 fiff-at cv-refl bt-ident-l cv-iff cv-imp cv-mp ded-iff q13_16 ded-a qcomp
    q13_17 ded-descex t3_3 ax-mp bt-and0 cv-bap0 cv-bvac0 cv-and cv-trans cv-red0 cv-sym cv-bl2
    bt-ident-r ded-fimp2 v.v v.u wall2 df-fimp2 v.k v.t wall df-all2 cv-ball00 bt-imp0 cv-all0
    cv-cbv0 )
    CDZEECFZGCFZHZGIJZEEGKZGIJZLZMVTAACFZBCFZHZBIJZAABKZBIJZLZMVTNOWDWFVTNCFZOCFZHZNOKZMZMZVTONWDPFZ
    ONWFPFZMZMVTWQHZWRMWTWRXDACQXDVTVTVTWQRVTSTXDCAQKAIZUAZHZNQKZQOKZHWRXGXHXIWOXHXGXGXFWOXHUBZXDXFU
    CZXFWONXEFZUBZMXFXJMNCXEUDXFXFXMXJXFUEZWOWOXLXHWOUEANQUFUGUHUITXGWQWOXGXDWQXDXFRVTWQUCTZWOWPRTUJ
    OQKZXIXGXPXIUBXGOQUKULWPXPXGXGXFWPXPUBZXKXFWPOXEFZUBZMXFXQMOCXEUDXFXFXSXQXNWPWPXRXPWPUEAOQUFUGUH
    UITXGWQWPXOWOWPUCTUJUJUMNQOUNTUOVTWQWRUPUQVTVTWSXCVTUEZWQXAWRXBWQONWCEIZFZGIFZXAYCWQYCOWOWBHZGIF
    ZWQYBYDGOYBNWAEIZFZNWBEIZFZHYDWAWBENURYGWOYIWBENCUSWBENUTVAVBVCYEOWOGIFZOWBGIZFZHWQWOWBGOURYJWOY
    LWPWOGOUTGOCUSVAVBVBVDXAYCWCEGNOVEVDVBWRONWEEIZFZGIFZXBYOWRYOONGKZGIFWRYNYPGOENGUFVCGONVFVBVDXBY
    OWEEGNOVEVDVBUHUHUIVGVTVTWGWNXTWGVHVIVHWDPFZVIVHWFPFZMZVIIJZVJZWNVHVIWDWFVKUUAVLVMYTPFZVLIVNZVMI
    ZVNZWNVMVLYTVOUUEVMVLVMWKPFZVLVMWMPFZMZVLIJZVJZWNUUEVIVHUUIPFZVIIVNZVHIZVNZUUJUUEWOVICFZHZNVIKZM
    ZVIIZVNZNIVNZUUNUUEWOVLCFZHZNVLKZMZVLIVNZNIVNUVAUUCUVFVMNNUUDFNUUBVMIFZVLIVNUVFUUBVMNVLVPUVGUVEV
    LUVGNVLVMYSVHIFZVIIFZVMIFZUVEUUBUVIVMNYSVHVIVMVLVEVCUVJNVMCFZUVBHZVMVLKZMZVMIFZUVEUVIUVNVMNUVIVL
    UVKUUOHZVMVIKZMZVIIFZUVNUVHUVRVIVLUVHVMYQVHIFZVMYRVHIFZMUVRYQYRVHVMVQUVTUVPUWAUVQUVTVMVIVHYAFZGI
    FZVHIFZUVPYQUWCVHVMWCEGVHVIVEVCUWDVMVHCFZUUOHZVHIZFZUVPUWCUWFVHVMUWCVIUWEWBHZGIFZUWFUWBUWIGVIUWB
    VHYFFZVHYHFZHUWIWAWBEVHURUWKUWEUWLWBEVHCUSWBEVHUTVAVBVCUWJVIUWEGIFZVIYKFZHUWFUWEWBGVIURUWMUWEUWN
    UUOUWEGVIUTGVICUSVAVBVBVCUWHVMUWEVHIZFZVMUUOVHIZFZHUVPUWEUUOVHVMURUWPUVKUWRUUOVHVMCUSUUOVHVMUTVA
    VBVBVBUWAVMVIVHYMFZGIFZVHIFZUVQYRUWTVHVMWEEGVHVIVEVCUXAVMVHVIKZVHIZFUVQUWTUXBVHVMUWTVIVHGKZGIFUX
    BUWSUXDGVIEVHGUFVCGVIVHVFVBVCVHVMVIUFVBVBUHVBVCUVSVLUVPVIIFZVLUVQVIIFZMUVNUVPUVQVIVLVQUXEUVLUXFU
    VMUXEVLUVKVIIFZVLUUOVIIFZHUVLUVKUUOVIVLURUXGUVKUXHUVBUVKVIVLUTVIVLCUSZVAVBVIVLVMVFUHVBVBVCUVONUV
    LVMIZFZNUVMVMIZFZMUVEUVLUVMVMNVQUXKUVCUXMUVDUXKNUVKVMIZFZNUVBVMIZFZHUVCUVKUVBVMNURUXOWOUXQUVBVMN
    CUSUVBVMNUTVAVBVMNVLUFUHVBVBVBVRVBVSUVFUUTNUUTUVFUURUVEVIVLVLUUSFVLUUPVIIFZVLUUQVIIFZMUVEUUPUUQV
    IVLVQUXRUVCUXSUVDUXRVLWOVIIFZUXHHUVCWOUUOVIVLURUXTWOUXHUVBWOVIVLUTUXIVAVBVIVLNVFUHVBVSVDVRVBUUNU
    VAUULUUTVHNNUUMFNUUKVHIFZVIIVNUUTUUKVHNVIVPUYAUURVIUYANVIVHUUHVMIFZVLIFZVHIFZUURUUKUYCVHNUUHVMVL
    VHVIVEVCUYDNUWFUXBMZVHIFZUURUYCUYEVHNUYCVIUWEUVBHZVHVLKZMZVLIFZUYEUYBUYIVLVIUYBVHUUFVMIFZVHUUGVM
    IFZMUYIUUFUUGVMVHVQUYKUYGUYLUYHUYKVHVLVMWJAIFZBIFZVMIFZUYGUUFUYNVMVHWJABVMVLVEVCUYOVHUXJFZUYGUYN
    UVLVMVHUYNVLUVKWIHZBIFZUVLUYMUYQBVLUYMVMWHAIFZVMWIAIFZHUYQWHWIAVMURUYSUVKUYTWIAVMCUSWIAVMUTVAVBV
    CUYRVLUVKBIFZVLWIBIFZHUVLUVKWIBVLURVUAUVKVUBUVBUVKBVLUTBVLCUSVAVBVBVCUYPVHUXNFZVHUXPFZHUYGUVKUVB
    VMVHURVUCUWEVUDUVBVMVHCUSUVBVMVHUTVAVBVBVBUYLVHVLVMWLAIFZBIFZVMIFZUYHUUGVUFVMVHWLABVMVLVEVCVUGVH
    UXLFUYHVUFUVMVMVHVUFVLVMBKZBIFUVMVUEVUHBVLAVMBUFVCBVLVMVFVBVCVMVHVLUFVBVBUHVBVCUYJVIUYGVLIFZVIUY
    HVLIFZMUYEUYGUYHVLVIVQVUIUWFVUJUXBVUIVIUWEVLIFZVIUVBVLIFZHUWFUWEUVBVLVIURVUKUWEVULUUOUWEVLVIUTVL
    VICUSVAVBVLVIVHVFUHVBVBVCUYFNUWGFZNUXCFZMUURUWFUXBVHNVQVUMUUPVUNUUQVUMNUWOFZNUWQFZHUUPUWEUUOVHNU
    RVUOWOVUPUUOVHNCUSUUOVHNUTVAVBVHNVIUFUHVBVBVBVRVBVSVDVBUUJUUNVHVIUUIVOVDVBWNUUJVMVLWKWMVKVDVBVBV
    BUHUI $.
$}

$( q14_121: PM *14.121, Vol. I (1910) p. 185: |- :. ph x . <->_x . x = b : ph x . <->_x . x = c : -> . b = c. PM's b and c are the variables vb and vc, since b and c are formula variables in the file. $)
${
  $d vb x $.
  $d vc x $.
  q14_121 $p |- ( ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( fiff ph ( \ x . ( x = vc ) ) ) ) -> ( vb = vc ) ) $=
    ( wap wident tlam wfiff wa wb t2_08 t3_27 qsyl wi fiff-at cv-refl bt-ident-l cv-iff cv-imp
    cv-mp t3_26 only-sat ded-iff )
    CBEZCDFZBACFAGHZBADFAGZHZIZUIUHUDUEJZUIUIUHUIKZUFUHLMUHUDCUGEZJZNUHUJNCBUGOUHUHUMUJUHPUDUDULUEUD
    PACDQRSTMUIUFUDUIUIUFUKUFUHUAMABCUBMUC $.
$}

$( q14_122: PM *14.122, Vol. I (1910) p. 185: |- :. ph x . <->_x . x = b : <-> : ph x . ->_x . x = b : ph b : <-> : ph x . ->_x . x = b : (Ex) . ph x. The chain of equivalences means (p <-> q) and (q <-> r), as in *4.02; it is written so. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d i n $.
  $d i ph $.
  $d i v $.
  $d i vb $.
  $d i x $.
  $d m ph $.
  $d m vb $.
  $d m x $.
  $d n ph $.
  $d n vb $.
  $d n x $.
  $d ph v $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  q14_122 $p |- ( ( ( fiff ph ( \ x . ( x = vb ) ) ) <-> ( ( fimp ph ( \ x . ( x = vb ) ) ) /\ ( ph vb ) ) ) /\ ( ( ( fimp ph ( \ x . ( x = vb ) ) ) /\ ( ph vb ) ) <-> ( ( fimp ph ( \ x . ( x = vb ) ) ) /\ ( ex ph ) ) ) ) $=
    ( wident tlam wfiff wfimp wap wa wb wex v.i wi wall v.n t3_26 t2_08 qsyl fiff-at cv-refl
    bt-ident-l cv-iff cv-imp cv-mp t3_27 ded-iff t3_3 ax-mp bt-imp0 cv-bap0 cv-trans cv-sym
    q10_11_21 cv-all0 df-fimp only-sat qcomp ax-10.1 ded-mp q13_101 ded-a q13_16 ded-iffi
    ded-fiff v.v df-fiff qiffI q9_1 v.m ded-ex qandI )
    BACDAEZFZBVLGZCBHZIZJVPVNBKZIZJVMVPVMVNVOVMLBHZLCDZMZLEZNZMVMVNMVMOWBVMOBHZOCDZMZMZVMOWBHZMVMWDI
    ZWEMWGWDWEWIWIVMWDWEJZWIVMVMVMWDPVMQZRVMWDOVLHZJZMVMWJMOBVLSVMVMWMWJVMTZWDWDWLWEWDTZAOCUAUBUCUDR
    VMWDUEUFVMWDWEUGUHVMVMWFWHWNWHWFWHOVSLEZHZOVTLEZHZMWFVSVTLOUIWQWDWSWELOBUJLOCUAZUCUKZULUCUDUMVMV
    MWCVNWNWCVSLVLHZMZLENZVNWAXCLVSVSVTXBVSTZXBVTALCUAZULUCUNVNXDLBVLUOZULUKUCUDVMVMVOWKABCUPRUQVPBW
    RFZMVPVMMVPOBWRVPWJMVPWDWSJZMWDWEVPVPWDIZWEMVPWFMWDWEXJXJWCWFXJVNMXJWCMXJVPVNXJVPVPVPWDPVPQZRVNV
    OPZRXJXJVNWCXJTVNXDWCXGXCWALVSVSXBVTXEXFUCUNUKZUCUDWCWHMWCWFMOWBURWCWCWHWFWCTZXAUCUDRVPWDUEUSVPW
    DWEUGUHVPWEIZWDMVPWEWDMMVOWDXOCODZVOWDMZXOXPXQMXOCOBUTVAWEXPXOWEXPJXOOCVBVAVPWEUEUFUSXOVPVOVPWEP
    VPVPVOXKVNVOUERZRUSVPWEWDUGUHVCVPVPWJXIVPTZWDWDWEWSWOWSWEWTULUBUCUDVDVPVPXHVMXSXHVEBHZVEWRHZJZVE
    ENZVMVEBWRVFYCXTVEVLHZJZVEENZVMYBYEVEXTXTYAYDXTTYAVECDZYDLVECUAYDYGAVECUAULUKUBUNVMYFVEBVLVFULUK
    UKUCUDVGVPVRVPVNVQVPVPVNXKXLRVPVOVQXRCBVHRUQVRVNVOVRVRVNVRQZVNVQPZRVOVRVIBVRVRVQYHVNVQUERVIBHZVO
    VRYJIZVICDZYJVOMZYKYLYMMYKVICBUTVAYJYLYKYKWCYJYLMZYKVNMYKWCMYKVRVNYKVRVRVRYJPYHRYIRYKYKVNWCYKTXM
    UCUDWCVIWBHZMWCYNMVIWBURWCWCYOYNXNYOVIWPHZVIWRHZMYNVSVTLVIUIYPYJYQYLLVIBUJLVICUAUCUKUCUDRVRYJUEZ
    USUSYRUSVJUQVGVK $.
$}

$( q14_123: PM *14.123, Vol. I (1910) p. 185: |- :. ph(z, w) . <->_{z,w} . z = x . w = y : <-> : ph(z, w) . ->_{z,w} . z = x . w = y : ph(x, y) : <-> : ph(z, w) . ->_{z,w} . z = x . w = y : (Ez, w) . ph(z, w). The chain of equivalences means (p <-> q) and (q <-> r), as in *4.02; it is written so. $)
${
  $d d j $.
  $d d o $.
  $d d ph2 $.
  $d d t $.
  $d d w $.
  $d d x $.
  $d d y $.
  $d d z $.
  $d i j $.
  $d i k $.
  $d i m $.
  $d i n $.
  $d i o $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i x $.
  $d i y $.
  $d j k $.
  $d j m $.
  $d j n $.
  $d j o $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j x $.
  $d j y $.
  $d k m $.
  $d k ph2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d m n $.
  $d m ph2 $.
  $d m t $.
  $d m u $.
  $d m v $.
  $d m w $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph2 $.
  $d n w $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d o ph2 $.
  $d o v $.
  $d o w $.
  $d o x $.
  $d o y $.
  $d o z $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x z $.
  $d y z $.
  q14_123 $p |- ( ( ( fiff2 ph2 ( \ z . ( \ w . ( ( z = x ) /\ ( w = y ) ) ) ) ) <-> ( ( fimp2 ph2 ( \ z . ( \ w . ( ( z = x ) /\ ( w = y ) ) ) ) ) /\ ( ( ph2 x ) y ) ) ) /\ ( ( ( fimp2 ph2 ( \ z . ( \ w . ( ( z = x ) /\ ( w = y ) ) ) ) ) /\ ( ( ph2 x ) y ) ) <-> ( ( fimp2 ph2 ( \ z . ( \ w . ( ( z = x ) /\ ( w = y ) ) ) ) ) /\ ( ex2 ph2 ) ) ) ) $=
    ( wident wa tlam tlam2 wfiff2 wfimp2 tap2 wap wb wex2 v.i v.j wi v.m v.n t3_26 t2_08 qsyl
    fiff2-at cv-refl cv-bl2 bt-and0 bt-ident-l cv-bvac0 cv-and cv-trans cv-red0 cv-iff cv-imp
    cv-mp t3_27 ded-iff t3_3 ax-mp cv-sym ded-fimp2 q13_15 ded-a qcomp ded-iffr v.v v.u wall2
    df-fimp2 v.k v.t wall df-all2 cv-ball00 bt-imp0 cv-bap2a cv-bap0 cv-all0 cv-cbv0 fimp2-at
    ded-mp q13_101 q13_16 ded-iffi ded-fiff2 df-fiff2 bt-iff0 qiffI wex q9_1 wn df-ex cv-bneg0
    cv-neg df-ex2 v.o v.d ded-ex qandI )
    ECCAFZDBFZGZDHIZJZEXCKZBAELZMZGZNXHXEEOZGZNXDXHXDEPPAFZQBFZGZQHIZKZXGGZRXDXHRXDXOXGXDSTEXNXDTSEL
    ZMZSAFZTBFZGZRZRZXDXRTSXNLMZRZRXDXRGZYARYCXRYAYFYFXDXRYANZYFXDXDXDXRUAXDUBZUCXDXRTSXCLMZNZRXDYGR
    STEXCUDXDXDYJYGXDUEZXRXRYIYAXRUEZYITSXBCHZMZDHMZYAXBCDSTUFYOTXSXAGZDHMZYAYNYPDTYNSWTCHZMZSXACHZM
    ZGYPWTXACSUGYSXSUUAXACSAUHXACSUIUJUKULYQTXSDHMZTXADHZMZGYAXSXADTUGUUBXSUUDXTXSDTUIDTBUHUJUKUKUKZ
    UMUNUOUCXDXRUPUQXDXRYAURUSXDXDYBYEYKXRXRYAYDYLYATSXMPHZMZQHMZYDUUHYAUUHTXSXLGZQHMZYAUUGUUIQTUUGS
    XKPHZMZSXLPHZMZGUUIXKXLPSUGUULXSUUNXLPSAUHXLPSUIUJUKULUUJTXSQHMZTXLQHZMZGYAXSXLQTUGUUOXSUUQXTXSQ
    TUIQTBUHUJUKUKUTYDUUHXMPQSTUFUTUKZUNUNUOVAXGAAFZBBFZGZXDXDXDXGUVANZYHXDXGBAXCLMZNZRXDUVBRABEXCUD
    XDXDUVDUVBYKXGXGUVCUVAXGUEZUVCBAYMMZDHMZUVAXBCDABUFUVGBUUSXAGZDHMZUVAUVFUVHDBUVFAYRMZAYTMZGUVHWT
    XACAUGUVJUUSUVKXACAAUHXACAUIUJUKULUVIBUUSDHMZBUUCMZGUVAUUSXADBUGUVLUUSUVMUUTUUSDBUIDBBUHUJUKUKUK
    UMUNUOUCXDUUSUUTUUSXDAVBVCUUTXDBVBVCVDVEVDXDXDXPXHYKXOXEXGXGXOVFVGVFELZMZVGVFXNLMZRZVGHIZVHZXEVF
    VGEXNVIUVSVJVKUVRLMZVJHVLZVKHZVLZXEVKVJUVRVMUWCVKVJVKELZMZVJVKXCLMZRZVJHIZVHZXEUWCVGVFUWHLMZVGHV
    LZVFHZVLZUWIUWCVGXQMZXSVGBFZGZRZVGHZVLZSHVLZUWMUWCVJXQMZXSVJBFZGZRZVJHVLZSHVLUWTUWAUXEVKSSUWBMSU
    VTVKHMZVJHVLUXEUVTVKSVJVNUXFUXDVJUXFSVJVKUVQVFHMZVGHMZVKHMZUXDUVTUXHVKSUVQVFVGVKVJUFULUXISUWEVKA
    FZUXBGZRZVKHMZUXDUXHUXLVKSUXHVJVGUWDMZUXJUWOGZRZVGHMZUXLUXGUXPVGVJUXGVKUVOVFHZMZVKUVPVFHMZRUXPUV
    OUVPVFVKVOUXSUXNUXTUXOVFVGVKEVPZUXTVKVGVFUUFMZQHMZVFHMZUXOUVPUYCVFVKXMPQVFVGUFULUYDVKVFAFZUWOGZV
    FHZMZUXOUYCUYFVFVKUYCVGUYEXLGZQHMZUYFUYBUYIQVGUYBVFUUKMZVFUUMMZGUYIXKXLPVFUGUYKUYEUYLXLPVFAUHXLP
    VFUIUJUKULUYJVGUYEQHMZVGUUPMZGUYFUYEXLQVGUGUYMUYEUYNUWOUYEQVGUIQVGBUHUJUKUKULUYHVKUYEVFHZMZVKUWO
    VFHZMZGUXOUYEUWOVFVKUGUYPUXJUYRUWOVFVKAUHUWOVFVKUIUJUKUKUKZUNUKULUXQVJUXNVGHMZVJUXOVGHMZRUXLUXNU
    XOVGVJVOUYTUWEVUAUXKVGVJUWDVQZVUAVJUXJVGHMZVJUWOVGHMZGUXKUXJUWOVGVJUGVUCUXJVUDUXBUXJVGVJUIVGVJBU
    HZUJUKZUNUKUKULUXMSUWEVKHZMZSUXKVKHZMZRUXDUWEUXKVKSVOVUHUXAVUJUXCVKVJSEVPZVUJSUXJVKHZMZSUXBVKHZM
    ZGUXCUXJUXBVKSUGVUMXSVUOUXBVKSAUHUXBVKSUIUJUKZUNUKUKUKVRUKVSUXEUWSSUWSUXEUWQUXDVGVJVJUWRMVJUWNVG
    HMZVJUWPVGHMZRUXDUWNUWPVGVJVOVUQUXAVURUXCVGVJXQVQZVURVJXSVGHMZVUDGUXCXSUWOVGVJUGVUTXSVUDUXBXSVGV
    JUIVUEUJUKZUNUKVSUTVRUKUWMUWTUWKUWSVFSSUWLMSUWJVFHMZVGHVLUWSUWJVFSVGVNVVBUWQVGVVBSVGVFUWGVKHMZVJ
    HMZVFHMZUWQUWJVVDVFSUWGVKVJVFVGUFULVVESUVOUYFRZVFHMZUWQVVDVVFVFSVVDVGVJUVNMZUYEUXBGZRZVJHMZVVFVV
    CVVJVJVGVVCVFVUGMZVFUWFVKHMZRVVJUWEUWFVKVFVOVVLVVHVVMVVIVKVJVFEVPZVVMVFVJVKYMMZDHMZVKHMZVVIUWFVV
    PVKVFXBCDVKVJUFULVVQVFVUIMZVVIVVPUXKVKVFVVPVJUXJXAGZDHMZUXKVVOVVSDVJVVOVKYRMZVKYTMZGVVSWTXACVKUG
    VWAUXJVWBXACVKAUHXACVKUIUJUKULVVTVJUXJDHMZVJUUCMZGUXKUXJXADVJUGVWCUXJVWDUXBUXJDVJUIDVJBUHUJUKUKU
    LVVRVFVULMZVFVUNMZGVVIUXJUXBVKVFUGVWEUYEVWFUXBVKVFAUHUXBVKVFUIUJUKUKUKZUNUKULVVKVGVVHVJHMZVGVVIV
    JHMZRVVFVVHVVIVJVGVOVWHUVOVWIUYFVJVGUVNVQZVWIVGUYEVJHMZVGUXBVJHMZGUYFUYEUXBVJVGUGVWKUYEVWLUWOUYE
    VJVGUIVJVGBUHUJUKZUNUKUKULVVGSUXRMZSUYGMZRUWQUVOUYFVFSVOVWNUWNVWOUWPVFVGSEVPZVWOSUYOMZSUYQMZGUWP
    UYEUWOVFSUGVWQXSVWRUWOVFSAUHUWOVFSUIUJUKZUNUKUKUKVRUKVSUTUKUWIUWMVFVGUWHVMUTUKXEUWIVKVJEXCVIUTUK
    UKUKUVEUJUNUOXHEXNJZRXHXDRXHSTEXNXHYGRXHXRYDNZRXRYAXHXHXRGZYARXHYBRXRYAVXBVXBXEYBVXBXHXEVXBXHXHX
    HXRUAXHUBZUCXEXGUAZUCXEXRYIRZRXEYBRSTEXCVTXEXEVXEYBXEUEZXRXRYIYAYLUUEUNUNUOUCXHXRUPWAXHXRYAURUSX
    HYAGZXRRXHYAXRRRBXQMZXRVXGBTFZVXHXRRZVXGVXIVXJRVXGBTXQWBVCXTVXIVXGXTVXINVXGTBWCVCVXGYAXTXHYAUPZX
    SXTUPUCUQWAXGVXHVXGASFZXGVXHRZVXGVXLVXMRZVXGVXLABUWDMVKHZMZSVXOMZRZRVXNASVXOWBVXLVXLVXRVXMVXLUEV
    XPXGVXQVXHVKBAEVPVKBSEVPUNUNUOVCXSVXLVXGXSVXLNVXGSAWCVCVXGYAXSVXKXSXTUAUCUQWAVXGXHXGXHYAUAXHXHXG
    VXCXEXGUPUCZUCWAWAXHYAXRURUSWDXHXHYGVXAXHUEZXRXRYAYDYLUURUMUNUOWEXHXHVWTXDVXTVWTVFUVOUVPNZVGHIZV
    HZXDVFVGEXNWFVYCVJVKVYBLMZVJHVLZVKHZVLZXDVKVJVYBVMVYGVKUWEUWFNZVJHIZVHZXDVYGVGVFVYILMZVGHVLZVFHZ
    VLZVYJVYGUWNUWPNZVGHZVLZSHVLZVYNVYGUXAUXCNZVJHVLZSHVLVYRVYEVYTVKSSVYFMSVYDVKHMZVJHVLVYTVYDVKSVJV
    NWUAVYSVJWUASVJVKVYAVFHMZVGHMZVKHMZVYSVYDWUCVKSVYAVFVGVKVJUFULWUDSUWEUXKNZVKHMZVYSWUCWUEVKSWUCVJ
    UXNUXONZVGHMZWUEWUBWUGVGVJWUBUXSUXTNWUGUVOUVPVFVKWGUXSUXNUXTUXOUYAUYSUMUKULWUHUYTVUANWUEUXNUXOVG
    VJWGUYTUWEVUAUXKVUBVUFUMUKUKULWUFVUHVUJNVYSUWEUXKVKSWGVUHUXAVUJUXCVUKVUPUMUKUKUKVRUKVSVYTVYQSVYQ
    VYTVYOVYSVGVJVJVYPMVUQVURNVYSUWNUWPVGVJWGVUQUXAVURUXCVUSVVAUMUKVSUTVRUKVYNVYRVYLVYQVFSSVYMMSVYKV
    FHMZVGHVLVYQVYKVFSVGVNWUIVYOVGWUISVGVFVYHVKHMZVJHMZVFHMZVYOVYKWUKVFSVYHVKVJVFVGUFULWULSUVOUYFNZV
    FHMZVYOWUKWUMVFSWUKVGVVHVVINZVJHMZWUMWUJWUOVJVGWUJVVLVVMNWUOUWEUWFVKVFWGVVLVVHVVMVVIVVNVWGUMUKUL
    WUPVWHVWINWUMVVHVVIVJVGWGVWHUVOVWIUYFVWJVWMUMUKUKULWUNVWNVWONVYOUVOUYFVFSWGVWNUWNVWOUWPVWPVWSUMU
    KUKUKVRUKVSUTUKVYJVYNVFVGVYIVMUTUKXDVYJVKVJEXCWFUTUKUKUKUNUOWHXHXJXHXEXIXHXHXEVXCVXDUCXHQPELZMQH
    ZWIZPHZWIZRXHXIRXHQXFMZQHZWIZWVAXHXFWIZRXHWVDRXHXGWVEVXSBXFWJUCXHXHWVEWVDVXTWVEWVBWKZQHZVLZWKZWV
    DQXFWLWVIVFWVCMZWKZVFHVLZWKZWVDWVHWVLWVHVFXFMZWKZVFHVLZWVLWVFWVOQVFVFWVGMWVKWVOWVBQVFWMWVJWVNQVF
    XFVQZWNUKVSWVOWVKVFWVNWVJWVJWVNWVQUTWNVRZUKWNWVDWVMVFWVCWLUTZUKUKUNUOAWUTMZWVARWVDWVARAWUTWJWVTW
    VDWVAWVAWVTWVPWKZWVDWVTAVFWURMZWKZVFHZVLZWKZPHZMZWWAWUSWWFPAVFWURWLZULWWHAWWEPHZMZWKWWAWWEPAWMWW
    KWVPWWKAWWCPHZMZVFHVLWVPWWCPAVFVNWWMWVOVFWWMAWWBPHZMZWKWVOWWBPAWMWWOWVNWWOAVFWUQMZPHZMWVNWWBWWPP
    AQVFWUQVQZULPVFAEVPUKWNUKVRUKWNUKUKWWAWVMWVDWVPWVLWVRWNWVSUKUKWVAUEUNUOUCXHXHWVAXIVXTWVAVFWUTMZW
    KZVFHZVLZWKZXIVFWUTWLWXCPUVNMPHZWIZVFHZWIZXIWXCQWXFMZWKZQHZVLZWKZWXGWXBWXKWXBVFVGELZMZWKZVFHZVLZ
    WKZWKZVGHVLZWXKWXBVKWXMMZWKZVKHVLZWKZWKZVGHVLWXTWWTWYEVFVGVGWXAMVGWWSVFHMZWKWYEWWSVFVGWMWYFWYDWY
    FVGUVOWKZVGHZVLZWKZVFHMZWYDWWSWYJVFVGWWSVFWWGMZWYJWUSWWFPVFWWIULWYLVFWWJMZWKWYJWWEPVFWMWYMWYIWYM
    VFVGWUQMZWKZVGHVLZPHMZWYIWWEWYPPVFWWCWYOVFVGVGWWDMVGWWBVFHMZWKWYOWWBVFVGWMWYRWYNWYRVGWWPVFHMWYNW
    WBWWPVFVGWWRULVFVGWUQVQUKWNUKVSULWYQVFWYOPHMZVGHVLWYIWYOPVFVGVNWYSWYGVGWYSVFWYNPHMZWKWYGWYNPVFWM
    WYTUVOPVGVFEVPWNUKVRUKUKWNUKUKULWYKVGWYIVFHMZWKWYDWYIVFVGWMXUAWYCXUAVGVKUVNMZWKZVKHVLZVFHMZWYCWY
    IXUDVFVGWYGXUCVGVKVKWYHMVKUVOVGHMZWKXUCUVOVGVKWMXUFXUBVGVKUVNVQWNUKVSULXUEVGXUCVFHMZVKHVLWYCXUCV
    FVGVKVNXUGWYBVKXUGVGXUBVFHMZWKWYBXUBVFVGWMXUHWYAVFVKVGEVPWNUKVRUKUKWNUKUKWNUKVSWYEWXSVGWYDWXRWYC
    WXQWXQWYCWXOWYBVFVKVKWXPMVKWXNVFHMZWKWYBWXNVFVKWMXUIWYAVFVKWXMVQWNUKVSUTWNWNVRUKWXKWXTWXIWXSQVGV
    GWXJMVGWXHQHMZWKWXSWXHQVGWMXUJWXRXUJVGVGQELZMZWKZVGHZVLZWKZQHMZWXRWXHXUPQVGWXHQVGWXDMZWKZVGHVLZW
    KZVFHMZXUPWXEXVAVFQVGWXDWLULXVBQXUTVFHMZWKXUPXUTVFQWMXVCXUOXVCQXUSVFHMZVGHVLXUOXUSVFQVGVNXVDXUMV
    GXVDQXURVFHMZWKXUMXURVFQWMXVEXULXVEQUXRMXULXURUVOVFQPVGUVNVQULVFVGQEVPUKWNUKVRUKWNUKUKULXUQVGXUO
    QHMZWKWXRXUOQVGWMXVFWXQXVFVGVFXUKMZWKZVFHVLZQHMZWXQXUOXVIQVGXUMXVHVGVFVFXUNMVFXULVGHMZWKXVHXULVG
    VFWMXVKXVGVGVFXUKVQWNUKVSULXVJVGXVHQHMZVFHVLWXQXVHQVGVFVNXVLWXOVFXVLVGXVGQHMZWKWXOXVGQVGWMXVMWXN
    QVFVGEVPWNUKVRUKUKWNUKUKWNUKVSUTUKWNWXGWXLQWXFWLUTUKXIWXGVFPEWOUTUKUKUNUOVDXJXEXGXJXJXEXJUBZXEXI
    UAZUCXGXJWPWUTXJXIRXJWVARXJXJXIXVNXEXIUPUCXJXJXIWVAXJUEZPQEWOUNUOXJQWPELZMQHZWIZGZXGRXJWPWUTMZGZ
    XGRXGXVTWQXVRXJXVSUPXVTWQXVQMZGZXGRXVTWQXVRMZGZXGRWQXFMZXGXWDWQBFZXWGXGRZXWDXWHXWIRXWDWQBXFWBVCX
    WDWPAFZXWHGZXWHXWCXWKXWDXWDXEXWCXWKRZXWDXJXEXWDXVTXJXVTXWCUAXVTXJXJXJXVSUAXVNUCUCXVOUCXEXWCWQWPX
    CLMZRZRXEXWLRWPWQEXCVTXEXEXWNXWLVXFXWCXWCXWMXWKXWCUEXWMWQWPYMMZDHMZXWKXBCDWPWQUFXWPWQXWJXAGZDHMZ
    XWKXWOXWQDWQXWOWPYRMZWPYTMZGXWQWTXACWPUGXWSXWJXWTXACWPAUHXACWPUIUJUKULXWRWQXWJDHMZWQUUCMZGXWKXWJ
    XADWQUGXXAXWJXXBXWHXWJDWQUIDWQBUHUJUKUKUKUNUNUOUCXVTXWCUPZWAZXWJXWHUPUCWAXWCXWGXWDXWJXWCXWGRZXWD
    XWJXXERZXWDXWJWPWQUWDMVKHZMZAXXGMZRZRXXFWPAXXGWBXWJXWJXXJXXEXWJUEXXHXWCXXIXWGVKWQWPEVPVKWQAEVPUN
    UNUOVCXWDXWKXWJXXDXWJXWHUAUCWAXXCWAWAXWDXWFXGXGXVTXVTXWCXWEXVTUEXWEXWCQWQXVQVQUTUJUVEUNUOWRXVTXW
    BXGXGXJXJXVSXWAXVPXVSVFXVQMZWKZVFHVLZWKZXWAXVSVFXVRMZWKZVFHVLZWKXXNVFXVRWLXXQXXMXXPXXLVFXXOXXKQV
    FXVQVQWNVRWNUKXWAXXNXWAWPWWGMZXXNWUSWWFPWPWWIULXXRWPWWJMZWKXXNWWEPWPWMXXSXXMXXSWPWWLMZVFHVLXXMWW
    CPWPVFVNXXTXXLVFXXTWPWWNMZWKXXLWWBPWPWMXYAXXKXYAWPWWQMXXKWWBWWPPWPWWRULPVFWPEVPUKWNUKVRUKWNUKUKU
    TUKUJUVEUNUOWRVDWHWS $.
$}

$( q14_124: PM *14.124, Vol. I (1910) p. 186: |- :. (Ex, y) : ph(z, w) . <->_{z,w} . z = x . w = y : <-> : (Ex, y) . ph(x, y) : ph(z, w) . ph(u, v) . ->_{z,w,u,v} . z = u . w = v. ->_{z,w,u,v} is written as (z, w) before ->_{u,v}. $)
${
  $d d g $.
  $d d i $.
  $d d j $.
  $d d k $.
  $d d m $.
  $d d n $.
  $d d o $.
  $d d ph2 $.
  $d d t $.
  $d d va $.
  $d d vc $.
  $d d w $.
  $d d x $.
  $d d y $.
  $d d z $.
  $d g i $.
  $d g j $.
  $d g k $.
  $d g l $.
  $d g m $.
  $d g n $.
  $d g o $.
  $d g ph2 $.
  $d g t $.
  $d g u $.
  $d g v $.
  $d g w $.
  $d g x $.
  $d g y $.
  $d g z $.
  $d i j $.
  $d i k $.
  $d i l $.
  $d i m $.
  $d i n $.
  $d i o $.
  $d i ph2 $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i va $.
  $d i vc $.
  $d i w $.
  $d i x $.
  $d i y $.
  $d i z $.
  $d j k $.
  $d j l $.
  $d j m $.
  $d j n $.
  $d j o $.
  $d j ph2 $.
  $d j t $.
  $d j u $.
  $d j v $.
  $d j va $.
  $d j vc $.
  $d j w $.
  $d j x $.
  $d j y $.
  $d j z $.
  $d k l $.
  $d k m $.
  $d k n $.
  $d k o $.
  $d k ph2 $.
  $d k t $.
  $d k u $.
  $d k v $.
  $d k w $.
  $d k x $.
  $d k y $.
  $d k z $.
  $d l m $.
  $d l n $.
  $d l o $.
  $d l ph2 $.
  $d l t $.
  $d l u $.
  $d l v $.
  $d l w $.
  $d l x $.
  $d l y $.
  $d l z $.
  $d m n $.
  $d m o $.
  $d m ph2 $.
  $d m t $.
  $d m u $.
  $d m v $.
  $d m va $.
  $d m vc $.
  $d m w $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n o $.
  $d n ph2 $.
  $d n t $.
  $d n u $.
  $d n v $.
  $d n va $.
  $d n vc $.
  $d n w $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d o ph2 $.
  $d o t $.
  $d o va $.
  $d o vc $.
  $d o w $.
  $d o x $.
  $d o y $.
  $d o z $.
  $d ph2 t $.
  $d ph2 u $.
  $d ph2 v $.
  $d ph2 va $.
  $d ph2 vc $.
  $d ph2 w $.
  $d ph2 x $.
  $d ph2 y $.
  $d ph2 z $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u z $.
  $d v w $.
  $d v z $.
  $d va vc $.
  $d va w $.
  $d va x $.
  $d va y $.
  $d va z $.
  $d vc w $.
  $d vc x $.
  $d vc y $.
  $d vc z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q14_124 $p |- ( ( ex2 ( \ x . ( \ y . ( fiff2 ph2 ( \ z . ( \ w . ( ( z = x ) /\ ( w = y ) ) ) ) ) ) ) ) <-> ( ( ex2 ph2 ) /\ ( all2 ( \ z . ( \ w . ( fimp2 ( \ u . ( \ v . ( ( ( ph2 z ) w ) /\ ( ( ph2 u ) v ) ) ) ) ( \ u . ( \ v . ( ( z = u ) /\ ( w = v ) ) ) ) ) ) ) ) ) ) $=
    ( wident wa tlam tlam2 wfiff2 wex2 tap2 wap wfimp2 wall2 v.i v.k v.t v.j wall wi v.m wex
    t2_08 cv-refl df-ex2 wn df-ex cv-bl2 wb df-fiff2 cv-red0 df-all2 cv-ball00 bt-iff0 cv-bap2a
    bt-and0 bt-ident-l cv-bvac0 cv-and cv-trans cv-iff cv-bap0 bt-ident-r cv-all0 cv-cbv0 v.n
    cv-sym cv-neg cv-imp cv-mp t3_27 fiff2-at qsyl q13_15 ded-a qcomp ded-iffr q9_1 cv-bneg0
    v.o v.d v.va v.vc t3_26 ded-iff q13_16 q13_17 t3_3 ax-mp ded-fimp2 v.g df-fimp2 bt-imp0
    q10_11_21 ded-ex v.l q11_1 fimp2-at ded-mp q13_101 ded-iffi ded-fiff2 qiffI )
    AGCCAHZDBHZIZDJKZLZBJKZMZGMZCEDCGNOZFEGNOZIZFJKZECEHZDFHZIZFJKZPZDJKZQZIZXMXNRSTGNZOZUARGNZOZIZU
    AJKZRTRHZSUAHZIZUAJKZPZSJUBZTJZUBZIZUCXMYFUCUUAXMUDGCCRHZDUAHZIZDJKZLZUAJZUEZRJZXMXMUCXMUUIUEZUC
    XMUFXMXMXMUUJXMUGZXMUARXLNOZUAJZUEZRJZUEZUUJRUAXLUHUUPTUUOOZUIZTJUBZUIZUUJTUUOUJUUTTUUIOZUIZTJZU
    BZUIZUUJUUSUVDUURUVBTUUQUVAUUNUUHRTUUNTUUMOZUIZTJUBZUIZUUHTUUMUJUVITUUGOZUIZTJZUBZUIZUUHUVHUVMUV
    GUVKTUVFUVJUULUUFUATUULUARXKAJZOZBJOZUUFXKABRUAUKUVQYHYOULZSJUBZTJZUBZUUFUVQUASUAGNZOZUARHZSBHZI
    ZULZSJUBZUAJZUBZBJOZUWAUVPUWJBUAUVPRTRYGOZRTXJNOZULZRJKZQZAJZOZUWJXKUWPARTRGXJUMZUNUWRRSUAUWONOZ
    SJUBZUAJUBZAJZOZUWJUWPUXBARUASUWOUOZUNUXDRUXAAJZOZUAJUBUWJUXAARUAUPUXGUWHUAUXGRUWTAJZOZSJUBUWHUW
    TARSUPUXIUWGSUXIRSUAUWNTJOZRJOZAJZOZUWGUWTUXKARUWNTRUASUKZUNUXMRUWCUAAHZUWEIZULZAJZOZUWGUXKUXQAR
    UXKSRUWBOZUXORBHZIZULZRJOZUXQUXJUYCRSUXJUAUWLTJZOZUAUWMTJOZULUYCUWLUWMTUAUQUYFUXTUYGUYBTRUAGURZU
    YGUARTXICJOZDJOZTJOZUYBUWMUYJTUAXICDTRUKUNUYKUATAHZUYAIZTJOZUYBUYJUYMTUAUYJRUYLXHIZDJOZUYMUYIUYO
    DRUYITXGCJOZTXHCJOZIUYOXGXHCTUSUYQUYLUYRXHCTAUTXHCTVAZVBVCUNUYPRUYLDJOZRXHDJOZIUYMUYLXHDRUSUYTUY
    LVUAUYAUYLDRVADRBUTZVBVCVCUNUYNUAUYLTJOZUAUYATJOZIUYBUYLUYATUAUSVUCUXOVUDUYATUAAUTUYATUAVAZVBVCV
    CVCVDVCUNUYDSUXTRJOZSUYBRJOZULUXQUXTUYBRSUQVUFUWCVUGUXPRSUWBVEZVUGSUXORJOZSUYARJOZIUXPUXOUYARSUS
    VUIUXOVUJUWEUXORSVARSBUTZVBVCVDVCVCZUNUXSRUWCAJZOZRUXPAJZOZULUWGUWCUXPARUQVUNUWCVUPUWFUWCARVAVUP
    RUXOAJZOZRUWEAJZOZIUWFUXOUWEARUSVURUWDVUTUWEARUAVFUWEARVAVBVCVDVCVCVCVGVCVGVCVCVCUNUWKUAYHYMUWEI
    ZULZSJUBZTJUBZBJOZUWAUWJVVDBUAUWHVVCUATTUWIOTUWGUAJOZSJUBVVCUWGUATSUPVVFVVBSVVFTUWCUAJZOZTUWFUAJ
    OZULVVBUWCUWFUATUQVVHYHVVIVVAUASTGURZVVITUWDUAJOZTUWEUAJZOZIVVAUWDUWEUATUSVVKYMVVMUWEUATRUTUWEUA
    TVAVBVCVDVCVGVCVHUNVVEUAVVCBJOZTJUBUWAVVCBUATUPVVNUVSTVVNUAVVBBJOZSJUBUVSVVBBUASUPVVOUVRSVVOUAYH
    BJOZUAVVABJOZULUVRYHVVABUAUQVVPYHVVQYOYHBUAVAVVQUAYMBJOZUAUWEBJZOZIYOYMUWEBUAUSVVRYMVVTYNYMBUAVA
    BUASVFZVBVCVDVCVGVCVGVCVCVCUWATYHSTUUENOZULZSJKZQZUUFUWAVIUDVWDNOZVIJUBZUDJUBZVWEUWASUDGNZOZUDRH
    ZYNIZULZSJZUBZUDJUBVWHUVSVWOTUDUDUVTOUDUVRTJOZSJUBVWOUVRTUDSUPVWPVWMSVWPUDYHTJZOZUDYOTJOZULVWMYH
    YOTUDUQVWRVWJVWSVWLTSUDGURZVWSUDYMTJOZUDYNTJOZIVWLYMYNTUDUSVXAVWKVXBYNTUDRUTYNTUDVAVBVCZVDVCVGVC
    VHVWOVWGUDVWOVIVWIOZVWKVIUAHZIZULZVIJUBVWGVWMVXGSVIVIVWNOZVIVWJSJZOZVIVWLSJOZULVXGVWJVWLSVIUQVXJ
    VXDVXKVXFSVIVWIVEZVXKVIVWKSJOZVIYNSJZOZIVXFVWKYNSVIUSVXMVWKVXOVXEVWKSVIVASVIUAUTVBVCVDVCZVHVXGVW
    FVIVXGVIUDVWCTJOZSJOZVWFVXRVXGVXRVXHVXGVXQVWMSVIVXQVWRUDVWBTJOZULVWMYHVWBTUDUQVWRVWJVXSVWLVWTVXS
    UDSTUUDCJOZDJOZTJOZVWLVWBVYATUDUUDCDTSUKUNVYBVWSVWLVYAYOTUDVYASYMUUCIZDJOZYOVXTVYCDSVXTTUUBCJOZT
    UUCCJOZIVYCUUBUUCCTUSVYEYMVYFUUCCTRUTUUCCTVAZVBVCUNVYDSYMDJOZSUUCDJZOZIYOYMUUCDSUSVYHYMVYJYNYMDS
    VADSUAUTVBVCVCUNVXCVCVCVDVCUNVXPVCZVJVWFVXRVWCTSUDVIUKZVJVCVGVCVGVCVWEVWHUDVIVWDUOZVJVCUUFVWETSG
    UUEUMZVJVCVCVCUNVKVGVKUUHUVNTUUGUJZVJVCVCUNVKVGVKUUJUVETUUIUJZVJVCVCVCVLVMXMGCCUDHZUUCIZDJKZLZUA
    JZUEZIZUUAUCXMUDUUIOZIZUUAUCUUAWUCVIWUAXMWUBVNWUCGCVYQDVIHZIZDJKZLZIZUUAUCWUCVIWUAOZIZUUAUCWUJXN
    YTWUJYJUAJZUEZRJZUEZUCWUJXNUCWUJUAVWIOZUAJZUEZWUPWUJVWIUEZUCWUJWUSUCWUJVXDWUTVXDUDUDHZVIVIHZIZWU
    JWUJWUIVXDWVCULZWUCWUIVNZWUIVXDVIUDWUHNOZULZUCWUIWVDUCUDVIGWUHVOWUIWUIWVGWVDWUIUGZVXDVXDWVFWVCVX
    DUGZWVFVIUDWUGCJZOZDJOZWVCWUGCDUDVIUKWVLVIWVAWUFIZDJOZWVCWVKWVMDVIWVKUDVYQCJZOZUDWUFCJZOZIWVMVYQ
    WUFCUDUSWVPWVAWVRWUFCUDUDUTWUFCUDVAVBVCUNWVNVIWVADJOZVIWUFDJZOZIWVCWVAWUFDVIUSWVSWVAWWAWVBWVADVI
    VADVIVIUTVBVCVCVCVDVLVMVPWUJWVAWVBWVAWUJUDVQVRWVBWUJVIVQVRVSVTVIVWIWAVPWUJWUJWUTWUSWUJUGZWUTWUQU
    IZUAJZUBZUIZWUSUAVWIUJWWFTWUROZUIZTJUBZUIZWUSWWEWWIWWETVWIOZUIZTJUBZWWIWWCWWLUATTWWDOWWHWWLWUQUA
    TWBWWGWWKUATVWIVEZVKVCVHWWLWWHTWWKWWGWWGWWKWWNVJVKVGZVCVKWUSWWJTWURUJVJZVCVCVLVMUDWUOOZWUPUCWUSW
    UPUCUDWUOWAWWQWUSWUPWUPWWQWWMUIZWUSWWQUDTWUMOZUIZTJZUBZUIZRJZOZWWRWUNWXCRUDTWUMUJZUNWXEUDWXBRJZO
    ZUIWWRWXBRUDWBWXHWWMWXHUDWWTRJZOZTJUBWWMWWTRUDTUPWXJWWLTWXJUDWWSRJZOZUIWWLWWSRUDWBWXLWWKWXLUDTYI
    OZRJZOWWKWWSWXMRUDUATYIVEZUNRTUDGURVCVKVCVGVCVKVCVCWWRWWJWUSWWMWWIWWOVKWWPVCVCWUPUGVLVMVPWUJWUJW
    UPXNWWBWUPTWUOOZUIZTJZUBZUIZXNTWUOUJWXTUWLRJZUEZTJZUEZXNWXTUAWYCOZUIZUAJZUBZUIZWYDWXSWYHWXSTSGNZ
    OZUIZTJZUBZUIZUIZSJUBZWYHWXSRWYJOZUIZRJUBZUIZUIZSJUBWYQWXQXUBTSSWXROSWXPTJOZUIXUBWXPTSWBXUCXUAXU
    CSYHUIZSJZUBZUIZTJOZXUAWXPXUGTSWXPTWXDOZXUGWUNWXCRTWXFUNXUITWXGOZUIXUGWXBRTWBXUJXUFXUJTSYIOZUIZS
    JUBZRJOZXUFWXBXUMRTWWTXULTSSWXAOSWWSTJOZUIXULWWSTSWBXUOXUKXUOSWXMTJOXUKWWSWXMTSWXOUNTSYIVEVCVKVC
    VHUNXUNTXULRJOZSJUBXUFXULRTSUPXUPXUDSXUPTXUKRJOZUIXUDXUKRTWBXUQYHRSTGURVKVCVGVCVCVKVCVCUNXUHSXUF
    TJZOZUIXUAXUFTSWBXUSWYTXUSSUWLUIZRJUBZTJOZWYTXUFXVATSXUDXUTSRRXUEORYHSJOZUIXUTYHSRWBXVCUWLSRYGVE
    ZVKVCVHUNXVBSXUTTJOZRJUBWYTXUTTSRUPXVEWYSRXVESUYEOZUIWYSUWLTSWBXVFWYRTRSGURZVKVCVGVCVCVKVCVCVKVC
    VHXUBWYPSXUAWYOWYTWYNWYNWYTWYLWYSTRRWYMORWYKTJOZUIWYSWYKTRWBXVHWYRTRWYJVEVKVCVHVJVKVKVGVCWYHWYQW
    YFWYPUASSWYGOSWYEUAJOZUIWYPWYEUASWBXVIWYOXVISUWCUIZSJZUBZUIZUAJOZWYOWYEXVMUASWYEUAUAWYAOZUIZUAJZ
    UBZUIZTJOZXVMWYBXVSTUAUAWYAUJUNXVTUAXVRTJOZUIXVMXVRTUAWBXWAXVLXWAUAXUROZXVLXVRXUFTUAXVPXUDUASSXV
    QOSXVOUAJOZUIXUDXVOUASWBXWCYHXWCSUAYGOZUAJZOYHXVOXWDUASRUAYGVEUNUASYGVEVCVKVCVHUNXWBUAXUDTJOZSJU
    BXVLXUDTUASUPXWFXVJSXWFUAVWQOZUIXVJYHTUAWBXWGUWCTSUAGURVKVCVGVCVCVKVCVCUNXVNSXVLUAJOZUIWYOXVLUAS
    WBXWHWYNXWHSTUWBOZUIZTJUBZUAJOZWYNXVLXWKUASXVJXWJSTTXVKOTUWCSJZOZUIXWJUWCSTWBXWNXWISTUWBVEVKVCVH
    UNXWLSXWJUAJOZTJUBWYNXWJUASTUPXWOWYLTXWOSXWIUAJOZUIWYLXWIUASWBXWPWYKUATSGURVKVCVGVCVCVKVCVCVKVCV
    HVJVCVKWYDWYIUAWYCUJVJVCXNWYDTRGUHVJVCVCVLVMWUJWCYSWUJRSWCGNZOZYJIZUAJKZRWCRHZYNIZUAJKZPZSJZUBZU
    CWUJWCYSOZUCWUJWDXXEWUJRWDXWQOZYJIZUAJKZRXXAWDUAHZIZUAJKZPZUCWUJWDXXEOZUCWUJWEWFXXJXXMWUJXXHWFWE
    GNZOZIZWCWEHZWDWFHZIZUCZUCZWUJWFWEXXJNOZWFWEXXMNOZUCZUCWUJXXRIZXYAUCXYCXYGXXSXXTXYGWCUDHZUDWEHZI
    XXSXYGXYHXYIXYGXYHWDVIHZIZXYHXXHXYKXYGXYGWUIXXHXYKULZXYGWUJWUIWUJXXRWGWVEVPZWUIXXHWDWCWUHNOZULZU
    CWUIXYLUCWCWDGWUHVOWUIWUIXYOXYLWVHXXHXXHXYNXYKXXHUGXYNWDWCWVJOZDJOZXYKWUGCDWCWDUKXYQWDXYHWUFIZDJ
    OZXYKXYPXYRDWDXYPWCWVOOZWCWVQOZIXYRVYQWUFCWCUSXYTXYHYUAWUFCWCUDUTWUFCWCVAVBVCUNXYSWDXYHDJOZWDWVT
    OZIXYKXYHWUFDWDUSYUBXYHYUCXYJXYHDWDVADWDVIUTVBVCVCVCVDVLVMVPXYGXXRXXHWUJXXRVNZXXHXXQWGVPWHZXYHXY
    JWGVPWEUDHZXYIXYGYUFXYIULXYGWEUDWIVRXYGYUFWFVIHZIZYUFXXQYUHXYGXYGWUIXXQYUHULZXYMWUIXXQWFWEWUHNOZ
    ULZUCWUIYUIUCWEWFGWUHVOWUIWUIYUKYUIWVHXXQXXQYUJYUHXXQUGYUJWFWEWVJOZDJOZYUHWUGCDWEWFUKYUMWFYUFWUF
    IZDJOZYUHYULYUNDWFYULWEWVOOZWEWVQOZIYUNVYQWUFCWEUSYUPYUFYUQWUFCWEUDUTWUFCWEVAVBVCUNYUOWFYUFDJOZW
    FWVTOZIYUHYUFWUFDWFUSYURYUFYUSYUGYUFDWFVADWFVIUTVBVCVCVCVDVLVMVPXYGXXRXXQYUDXXHXXQVNVPWHZYUFYUGW
    GVPWHVSWCUDWEWJVPXYGXYJVIWFHZIXXTXYGXYJYVAXYGXYKXYJYUEXYHXYJVNVPYUGYVAXYGYUGYVAULXYGWFVIWIVRXYGY
    UHYUGYUTYUFYUGVNVPWHVSWDVIWFWJVPVSWUJXXRXYAWKWLWUJWUJXYBXYFWWBXXRXYDXYAXYEXXRWFWEXXIRJZOZUAJOZXY
    DYVDXXRYVDWFXXHUAXXPOZIZUAJOZXXRYVCYVFUAWFYVCWEXXHRJZOZWEYJRJZOZIYVFXXHYJRWEUSYVIXXHYVKYVEXXHRWE
    VARUAWEGURVBVCUNYVGWFXXHUAJZOZWFYVEUAJOZIXXRXXHYVEUAWFUSYVMXXHYVNXXQXXHUAWFVAUAWFXXPVEVBVCVCVJXY
    DYVDXXIRUAWEWFUKVJVCXYAWFWEXXLRJZOZUAJOZXYEYVQXYAYVQWFXXSXXKIZUAJOZXYAYVPYVRUAWFYVPWEXXARJZOZWEX
    XKRJZOZIYVRXXAXXKRWEUSYWAXXSYWCXXKRWEWCVFXXKRWEVAVBVCUNYVSWFXXSUAJOZWFXXKUAJZOZIXYAXXSXXKUAWFUSY
    WDXXSYWFXXTXXSUAWFVAUAWFWDVFVBVCVCVJXYEYVQXXLRUAWEWFUKVJVCVLVLVMWMWUJWUJXXNXXOWWBXXNXXHWNVIGNZOZ
    IZWCVIHZWDWNHZIZUCZWNJUBZVIJZUBZXXOXXNVIWNVIXXJNOZWNVIXXMNOZUCZWNJKZQZYWPVIWNXXJXXMWOYXASTYWTNOZ
    SJUBZTJUBZYWPTSYWTUOYXDXXHWNYGOZIZWCTHZYWKIZUCZWNJZUBZTJUBZYWPYXCYXKTYXCXXHYHIZYXGWDSHZIZUCZSJUB
    ZYXKYXBYXPSYXBSTYWSVIJOZWNJOZYXPYWSVIWNTSUKYXSSYXJOZYXPYXRYXIWNSYXRTYWQVIJOZTYWRVIJOZUCYXIYWQYWR
    VITWPYYAYXFYYBYXHYYATWNVIYVBOZUAJOZVIJOZYXFYWQYYDVITXXIRUAVIWNUKUNYYETYWIVIJOZYXFYYDYWIVITYYDWNX
    XHUAYWGOZIZUAJOZYWIYYCYYHUAWNYYCVIYVHOZVIYVJOZIYYHXXHYJRVIUSYYJXXHYYKYYGXXHRVIVARUAVIGURVBVCUNYY
    IWNYVLOZWNYYGUAJOZIYWIXXHYYGUAWNUSYYLXXHYYMYWHXXHUAWNVAUAWNYWGVEVBVCVCUNYYFTXXHVIJOZTYWHVIJOZIYX
    FXXHYWHVITUSYYNXXHYYOYXEXXHVITVAVIWNTGURVBVCZVCVCYYBTWNVIYVOOZUAJOZVIJOZYXHYWRYYRVITXXLRUAVIWNUK
    UNYYSTYWLVIJOZYXHYYRYWLVITYYRWNYWJXXKIZUAJOZYWLYYQUUUAUAWNYYQVIYVTOZVIYWBOZIUUUAXXAXXKRVIUSUUUCY
    WJUUUDXXKRVIWCVFXXKRVIVAVBVCUNUUUBWNYWJUAJOZWNYWEOZIYWLYWJXXKUAWNUSUUUEYWJUUUFYWKYWJUAWNVAUAWNWD
    VFVBVCVCUNYYTTYWJVIJOZTYWKVIJOZIYXHYWJYWKVITUSUUUGYXGUUUHYWKVITWCVFYWKVITVAVBVCZVCVCVLVCUNYXTSYX
    FWNJOZSYXHWNJOZUCYXPYXFYXHWNSWPUUUJYXMUUUKYXOUUUJSXXHWNJOZSYXEWNJOZIYXMXXHYXEWNSUSUUULXXHUUUMYHX
    XHWNSVAWNSYGVEVBVCUUUKSYXGWNJOZSYWKWNJOZIYXOYXGYWKWNSUSUUUNYXGUUUOYXNYXGWNSVAWNSWDVFVBVCVLVCZVCV
    CVGYXKYXQYXIYXPWNSUUUPVHVJVCVGYWPYXLYWNYXKVITTYWOOTYWMVIJOZWNJUBYXKYWMVITWNUPUUUQYXIWNUUUQYYFYYT
    UCYXIYWIYWLVITWPYYFYXFYYTYXHYYPUUUIVLVCVGVCVHVJVCVCVCXXOYWPXXOWDTUDTXWTNOZUDTXXCNOZUCZUDJKZQZSJO
    ZYWPXXDUUVBSWDTUDXWTXXCWOUNUUVCWDWDVIUUVANOZWDJZUBZVIJUBZSJOZYWPUUVBUUVGSWDVIWDUUVAUOUNUUVHWDUUV
    FSJOZVIJUBYWPUUVFSWDVIUPUUVIYWNVIUUVIWDXWRYWHIZYWJSWNHZIZUCZWNJUBZSJOZYWNUUVFUUVNSWDUUVDUUVMWDWN
    WNUUVEOWNWDVIUUUTTJOZUDJOZWDJOZUUVMUUVDUUVQWDWNUUUTTUDVIWDUKUNUUVRWNXWRWDYWGOZIZYWJSWDHZIZUCZWDJ
    OZUUVMUUVQUUWCWDWNUUVQWDXWRUDYWGOZIZYWJSUDHZIZUCZUDJOZUUWCUUVPUUWIUDWDUUVPVIUUURTJOZVIUUUSTJOZUC
    UUWIUUURUUUSTVIWPUUWKUUWFUUWLUUWHUUWKVIUDTXWSRJZOZUAJOZTJOZUUWFUUURUUWOTVIXWSRUATUDUKUNUUWPVIXWR
    UDYGOZIZTJOZUUWFUUWOUUWRTVIUUWOUDXWRXWDIZUAJOZUUWRUUWNUUWTUAUDUUWNTXWRRJZOZTYVJOZIUUWTXWRYJRTUSU
    UXCXWRUUXDXWDXWRRTVARUATGURVBVCUNUUXAUDXWRUAJZOZUDXWEOZIUUWRXWRXWDUAUDUSUUXFXWRUUXGUUWQXWRUAUDVA
    UAUDYGVEVBVCVCUNUUWSVIXWRTJOZVIUUWQTJOZIUUWFXWRUUWQTVIUSUUXHXWRUUXIUUWEXWRTVIVATUDVIGURVBVCVCVCU
    UWLVIUDTXXBRJZOZUAJOZTJOZUUWHUUUSUUXLTVIXXBRUATUDUKUNUUXMVIYXGUUWGIZTJOZUUWHUUXLUUXNTVIUUXLUDYXG
    YNIZUAJOZUUXNUUXKUUXPUAUDUUXKTYVTOZTYNRJZOZIUUXPXXAYNRTUSUUXRYXGUUXTYNRTWCVFYNRTVAVBVCUNUUXQUDYX
    GUAJOZUDYNUAJZOZIUUXNYXGYNUAUDUSUUYAYXGUUYCUUWGYXGUAUDVAUAUDSVFVBVCVCUNUUXOVIYXGTJOZVIUUWGTJOZIU
    UWHYXGUUWGTVIUSUUYDYWJUUYEUUWGTVIWCVFUUWGTVIVAVBVCVCVCVLVCUNUUWJWDUUWFUDJOZWDUUWHUDJOZUCUUWCUUWF
    UUWHUDWDWPUUYFUUVTUUYGUUWBUUYFWDXWRUDJOZWDUUWEUDJOZIUUVTXWRUUWEUDWDUSUUYHXWRUUYIUUVSXWRUDWDVAUDW
    DYWGVEVBVCUUYGWDYWJUDJOZWDUUWGUDJOZIUUWBYWJUUWGUDWDUSUUYJYWJUUYKUUWAYWJUDWDVAUDWDSVFVBVCVLVCVCUN
    UUWDWNUUVTWDJOZWNUUWBWDJOZUCUUVMUUVTUUWBWDWNWPUUYLUUVJUUYMUUVLUUYLWNXWRWDJZOZWNUUVSWDJOZIUUVJXWR
    UUVSWDWNUSUUYOXWRUUYPYWHXWRWDWNVAWDWNYWGVEVBVCUUYMWNYWJWDJOZWNUUWAWDJZOZIUUVLYWJUUWAWDWNUSUUYQYW
    JUUYSUUVKYWJWDWNVAWDWNSVFVBVCVLVCVCVCVHUNUUVOWDUUVMSJOZWNJUBYWNUUVMSWDWNUPUUYTYWMWNUUYTWDUUVJSJO
    ZWDUUVLSJOZUCYWMUUVJUUVLSWDWPUVUAYWIUVUBYWLUVUAWDXWRSJZOZWDYWHSJOZIYWIXWRYWHSWDUSUVUDXXHUVUEYWHS
    WDXWQVEYWHSWDVAVBVCUVUBWDYWJSJZOZWDUUVKSJZOZIYWLYWJUUVKSWDUSUVUGYWJUVUIYWKYWJSWDVASWDWNUTVBVCVLV
    CVGVCVCVGVCVCVCVJVCVLVMWQWUJWUJXXFXXGWWBXXFXWRWDWNGNZOZIZWCWNHZUUWAIZUCZWDJUBZWNJZUBZSJUBZXXGXXD
    UVURSXXDWNWDWNXWTNOZWDWNXXCNOZUCZWDJKZQZUVURWNWDXWTXXCWOUVVDUDTUVVCNOZUDJUBZTJUBZUVURTUDUVVCUOUV
    VGXWRWDYGOZIZYXGUUWAIZUCZWDJZUBZTJUBZUVURUVVFUVVMTUVVFUUWRUUXNUCZUDJUBZUVVMUVVEUVVOUDUVVEUDTUVVB
    WNJOZWDJOZUVVOUVVBWNWDTUDUKUVVRUDUVVLOZUVVOUVVQUVVKWDUDUVVQTUVUTWNJOZTUVVAWNJOZUCUVVKUVUTUVVAWNT
    WPUVVTUVVIUVWAUVVJUVVTTWDWNUUWMOZUAJOZWNJOZUVVIUVUTUVWCWNTXWSRUAWNWDUKUNUVWDTUVULWNJOZUVVIUVWCUV
    ULWNTUVWCWDXWRUAUVUJOZIZUAJOZUVULUVWBUVWGUAWDUVWBWNUUXBOZWNYVJOZIUVWGXWRYJRWNUSUVWIXWRUVWJUVWFXW
    RRWNVARUAWNGURVBVCUNUVWHWDUUXEOZWDUVWFUAJZOZIUVULXWRUVWFUAWDUSUVWKXWRUVWMUVUKXWRUAWDVAUAWDUVUJVE
    VBVCVCUNUVWETXWRWNJOZTUVUKWNJOZIUVVIXWRUVUKWNTUSUVWNXWRUVWOUVVHXWRWNTVAWNWDTGURVBVCZVCVCUVWATWDW
    NUUXJOZUAJOZWNJOZUVVJUVVAUVWRWNTXXBRUAWNWDUKUNUVWSTUVUNWNJOZUVVJUVWRUVUNWNTUVWRWDUVUMYNIZUAJOZUV
    UNUVWQUVXAUAWDUVWQWNYVTOZWNUUXSOZIUVXAXXAYNRWNUSUVXCUVUMUVXDYNRWNWCVFYNRWNVAVBVCUNUVXBWDUVUMUAJO
    ZWDUUYBOZIUVUNUVUMYNUAWDUSUVXEUVUMUVXFUUWAUVUMUAWDVAUAWDSVFVBVCVCUNUVWTTUVUMWNJOZTUUWAWNJOZIUVVJ
    UVUMUUWAWNTUSUVXGYXGUVXHUUWAWNTWCVFUUWAWNTVAVBVCZVCVCVLVCUNUVVSUDUVVIWDJOZUDUVVJWDJOZUCUVVOUVVIU
    VVJWDUDWPUVXJUUWRUVXKUUXNUVXJUDUUYNOZUDUVVHWDJOZIUUWRXWRUVVHWDUDUSUVXLXWRUVXMUUWQXWRWDUDVAWDUDYG
    VEVBVCUVXKUDYXGWDJOZUDUUYROZIUUXNYXGUUWAWDUDUSUVXNYXGUVXOUUWGYXGWDUDVAWDUDSVFVBVCVLVCZVCVCVGUVVM
    UVVPUVVKUVVOWDUDUVXPVHVJVCVGUVURUVVNUVUPUVVMWNTTUVUQOTUVUOWNJOZWDJUBUVVMUVUOWNTWDUPUVXQUVVKWDUVX
    QUVWEUVWTUCUVVKUVULUVUNWNTWPUVWEUVVIUVWTUVVJUVWPUVXIVLVCVGVCVHVJVCVCVCVGXXGUVUSXXGWCYQTJOZSJUBUV
    USYQTWCSUPUVXRUVURSUVXRWCUDVIUDYLNOZVIUDYPNOZUCZVIJKZQZTJOZUVURYQUVYCTWCUDVIYLYPWOZUNUVYDWCWDWCU
    VYBNOZWDJUBZWCJZUBZTJOZUVURUVYCUVYITWCWCWDUVYBUOZUNUVYJWCYHUVUKIZTWNHZUUWAIZUCZWDJUBZWNJUBZTJOZU
    VURUVYIUVYQTWCUVYGUVYPWCWNWNUVYHOWNUVYFWCJOZWDJUBUVYPUVYFWCWNWDUPUVYSUVYOWDUVYSWNWDWCUVYAUDJOZVI
    JOZWCJOZUVYOUVYFUWUAWCWNUVYAUDVIWCWDUKZUNUWUBWNYHXXHIZTWCHZUUWAIZUCZWCJOZUVYOUWUAUWUGWCWNUWUAWDY
    HVIXWQOZIZUWUESVIHZIZUCZVIJOZUWUGUVYTUWUMVIWDUVYTWCUVXSUDJOZWCUVXTUDJOZUCUWUMUVXSUVXTUDWCWPUWUOU
    WUJUWUPUWULUWUOWCVIUDYKRJOZUAJOZUDJOZUWUJUVXSUWURUDWCYKRUAUDVIUKUNUWUSWCYHVXDIZUDJOZUWUJUWURUWUT
    UDWCUWURVIYHWUQIZUAJOZUWUTUWUQUWVBUAVIUWUQUDYHRJZOZUDYVJOZIUWVBYHYJRUDUSUWVEYHUWVFWUQYHRUDVARUAU
    DGURVBVCUNUWVCVIYHUAJZOZVIWUROZIUWUTYHWUQUAVIUSUWVHYHUWVIVXDYHUAVIVAUAVIVWIVEVBVCVCUNUWVAWCYHUDJ
    OZWCVXDUDJZOZIUWUJYHVXDUDWCUSUWVJYHUWVLUWUIYHUDWCVAUDVIWCGURZVBVCVCVCUWUPWCVIUDYORJOZUAJOZUDJOZU
    WULUVXTUWVOUDWCYORUAUDVIUKUNUWVPWCTUDHZUWUKIZUDJOZUWULUWVOUWVRUDWCUWVOVIUWVQYNIZUAJOZUWVRUWVNUWV
    TUAVIUWVNUDYMRJOZUDUUXSOZIUWVTYMYNRUDUSUWWBUWVQUWWCYNRUDTVFYNRUDVAVBVCUNUWWAVIUWVQUAJOZVIUUYBOZI
    UWVRUWVQYNUAVIUSUWWDUWVQUWWEUWUKUWVQUAVIVAUAVISVFVBVCVCUNUWVSWCUWVQUDJOZWCUWUKUDJOZIUWULUWVQUWUK
    UDWCUSUWWFUWUEUWWGUWUKUDWCTVFUWUKUDWCVAVBVCVCVCVLVCUNUWUNWDUWUJVIJOZWDUWULVIJOZUCUWUGUWUJUWULVIW
    DWPUWWHUWUDUWWIUWUFUWWHWDYHVIJOZWDUWUIVIJOZIUWUDYHUWUIVIWDUSUWWJYHUWWKXXHYHVIWDVAVIWDXWQVEVBVCUW
    WIWDUWUEVIJOZWDUWUKVIJOZIUWUFUWUEUWUKVIWDUSUWWLUWUEUWWMUUWAUWUEVIWDVAVIWDSVFVBVCVLVCVCZUNUWUHWNU
    WUDWCJOZWNUWUFWCJOZUCUVYOUWUDUWUFWCWNWPUWWOUVYLUWWPUVYNUWWOWNYHWCJOZWNXXHWCJOZIUVYLYHXXHWCWNUSUW
    WQYHUWWRUVUKYHWCWNVAWCWDWNGURVBVCUWWPWNUWUEWCJOZWNUUWAWCJOZIUVYNUWUEUUWAWCWNUSUWWSUVYMUWWTUUWAWC
    WNTVFUUWAWCWNVAVBVCVLVCVCVCVGVCVHUNUVYRWCUVYPTJOZWNJUBUVURUVYPTWCWNUPUWXAUVUPWNUWXAWCUVYOTJOZWDJ
    UBUVUPUVYOTWCWDUPUWXBUVUOWDUWXBWCUVYLTJOZWCUVYNTJOZUCUVUOUVYLUVYNTWCWPUWXCUVULUWXDUVUNUWXCWCVWQO
    ZWCUVUKTJOZIUVULYHUVUKTWCUSUWXEXWRUWXFUVUKTSWCGURZUVUKTWCVAVBVCUWXDWCUVYMTJZOZWCUUWATJOZIUVUNUVY
    MUUWATWCUSUWXIUVUMUWXJUUWATWCWNUTZUUWATWCVAVBVCVLVCVGVCVGVCVCVCVCVGVCVJVCVLVMWQVSWUJWULUUAUUAWUC
    WUCWUIWUKWUCUGWUIWCWYJOZUUWGYWJIZULZWCJUBZSJZUBZWUKWUISUWXLWCSWUHNOZULZWCJKZQZUWXQSWCGWUHUMUWYAR
    TUWXTNOZRJUBZTJUBZUWXQTRUWXTUOUWYDWCYGOZUWVQYWJIZULZWCJZUBZTJUBZUWXQUWYCUWYITUWYCUWLUWVQRVIHZIZU
    LZRJUBZUWYIUWYBUWYMRUWYBRTUWXSSJOZWCJOZUWYMUWXSSWCTRUKUWYPRUWYHOZUWYMUWYOUWYGWCRUWYOTUWXLSJOZTUW
    XRSJOZULUWYGUWXLUWXRSTUQUWYRUWYEUWYSUWYFSWCTGURZUWYSTWCSWVJOZDJOZSJOZUWYFUWXRUXUBSTWUGCDSWCUKUNU
    XUCTUWXMSJOZUWYFUXUBUWXMSTUXUBWCUUWGWUFIZDJOZUWXMUXUAUXUEDWCUXUASWVOOZSWVQOZIUXUEVYQWUFCSUSUXUGU
    UWGUXUHWUFCSUDUTWUFCSVAVBVCUNUXUFWCUUWGDJOZWCWVTOZIUWXMUUWGWUFDWCUSUXUIUUWGUXUJYWJUUWGDWCVADWCVI
    UTVBVCVCUNUXUDTUUWGSJOZTUVUFOZIUWYFUUWGYWJSTUSUXUKUWVQUXULYWJSTUDUTYWJSTVAVBVCZVCVCVDVCUNUWYQRUW
    YEWCJOZRUWYFWCJOZULUWYMUWYEUWYFWCRUQUXUNUWLUXUOUWYLWCRYGVEUXUORUWVQWCJOZRYWJWCJOZIUWYLUWVQYWJWCR
    USUXUPUWVQUXUQUWYKUWVQWCRVAWCRVIUTVBVCVDVCZVCVCVGUWYIUWYNUWYGUWYMWCRUXURVHVJVCVGUWXQUWYJUWXOUWYI
    STTUWXPOTUWXNSJOZWCJUBUWYIUWXNSTWCUPUXUSUWYGWCUXUSUWYRUXUDULUWYGUWXLUWXMSTUQUWYRUWYEUXUDUWYFUWYT
    UXUMVDVCVGVCVHVJVCVCVCWUKUWXQWUKVITUWLRTVYSNOZULZRJKZQZUAJZOZUWXQVYTUXVCUAVITRGVYSUMZUNUXVEVIVIS
    UXVBNOZVIJZUBZSJUBZUAJZOZUWXQUXVCUXVJUAVISVIUXVBUOZUNUXVLVIUXVIUAJZOZSJUBUWXQUXVIUAVISUPUXVOUWXO
    SUXVOVIUWXLUUWGWCUAHZIZULZWCJUBZUAJOZUWXOUXVIUXVSUAVIUXVGUXVRVIWCWCUXVHOWCVISUXVATJOZRJOZVIJOZUX
    VRUXVGUXWBVIWCUXVATRSVIUKZUNUXWCWCVIWYJOZUUWGVXEIZULZVIJOZUXVRUXWBUXWGVIWCUXWBVIWYRUUWGRUAHZIZUL
    ZRJOZUXWGUXWAUXWKRVIUXWAXVFSUXUTTJOZULUXWKUWLUXUTTSUQXVFWYRUXWMUXWJXVGUXWMSRTVYRCJOZDJOZTJOZUXWJ
    UXUTUXWOTSVYRCDTRUKUNUXWPSUWVQUXWIIZTJOZUXWJUXWOUXWQTSUXWORUWVQUUCIZDJOZUXWQUXWNUXWSDRUXWNTWVOOZ
    VYFIUXWSVYQUUCCTUSUXXAUWVQVYFUUCCTUDUTVYGVBVCUNUXWTRUWVQDJOZRVYIOZIUXWQUWVQUUCDRUSUXXBUWVQUXXCUX
    WIUWVQDRVADRUAUTZVBVCVCUNUXWRSUWVQTJOZSUXWITJOZIUXWJUWVQUXWITSUSUXXEUUWGUXXFUXWITSUDUTUXWITSVAZV
    BVCVCVCVDVCUNUXWLVIWYRRJZOZVIUXWJRJOZULUXWGWYRUXWJRVIUQUXXIUXWEUXXJUXWFRVIWYJVEUXXJVIUUWGRJOZVIU
    XWIRJZOZIUXWFUUWGUXWIRVIUSUXXKUUWGUXXMVXEUUWGRVIVARVIUAUTVBVCVDVCVCZUNUXWHWCUXWEVIJOZWCUXWFVIJOZ
    ULUXVRUXWEUXWFVIWCUQUXXOUWXLUXXPUXVQVIWCWYJVEUXXPWCUUWGVIJOZWCVXEVIJOZIUXVQUUWGVXEVIWCUSUXXQUUWG
    UXXRUXVPUUWGVIWCVAVIWCUAUTVBVCVDVCVCVCVHUNUXVTVIUXVRUAJOZWCJUBUWXOUXVRUAVIWCUPUXXSUWXNWCUXXSVIUW
    XLUAJOZVIUXVQUAJOZULUWXNUWXLUXVQUAVIUQUXXTUWXLUXYAUWXMUWXLUAVIVAUXYAVIUUWGUAJZOZVIUXVPUAJOZIUWXM
    UUWGUXVPUAVIUSUXYCUUWGUXYDYWJUUWGUAVIVAUAVIWCVFVBVCVDVCVGVCVCVGVCVCVCVJVCVBUUAUGZVLVMWRWUCWUEUUA
    UUAXMXMWUBWUDUUKWUBVIUWBOZUAUDHZVITHZIZULZVIJUBZUAJZUBZUIZTJUBZUIZWUDWUBTWUAOZUIZTJUBZUIUXYPTWUA
    UJUXYSUXYOUXYRUXYNTUXYQUXYMUXYQUXWEUUWGUXYHIZULZVIJUBZSJUBZUXYMUXYQTUXVDOZUYUCVYTUXVCUATUXVFUNUY
    UDTUXVKOZUYUCUXVCUXVJUATUXVMUNUYUETUXVNOZSJUBUYUCUXVIUATSUPUYUFUYUBSUYUFTUXVGUAJOZVIJUBUYUBUXVGU
    ATVIUPUYUGUYUAVIUYUGTUXWBUAJOZUYUAUXVGUXWBUATUXWDUNUYUHTUXWGUAJOZUYUAUXWBUXWGUATUXXNUNUYUITUXWEU
    AJOZTUXWFUAJOZULUYUAUXWEUXWFUATUQUYUJUXWEUYUKUXYTUXWEUATVAUYUKTUXYBOZTVXEUAJOZIUXYTUUWGVXEUATUSU
    YULUUWGUYUMUXYHUUWGUATVAUATVIVFZVBVCVDVCVCVCVGVCVGVCVCVCUXYMUYUCUXYKUYUBUASSUXYLOSUXYJUAJOZVIJUB
    UYUBUXYJUASVIUPUYUOUYUAVIUYUOSUXYFUAJOZSUXYIUAJOZULUYUAUXYFUXYIUASUQUYUPUXWEUYUQUXYTUAVISGURUYUQ
    SUXYGUAJOZSUXYHUAJOZIUXYTUXYGUXYHUASUSUYURUUWGUYUSUXYHUASUDUTUXYHUASVAVBVCVDVCVGVCVHVJVCVKVGVKVC
    WUDUXYPWUDUDUVNRJZOZUXYPUUHUVNRUDVYOUNUYVAUDUVMRJZOZUIUXYPUVMRUDWBUYVCUXYOUYVCUDUVKRJZOZTJUBUXYO
    UVKRUDTUPUYVEUXYNTUYVEUDUVJRJZOZUIUXYNUVJRUDWBUYVGUXYMUYVGUDVXDVWKUXYHIZULZVIJUBZUDJZUBZRJZOZUXY
    MUVJUYVLRUDUVJTVWEUAJOZUYVLUUFVWEUATVYNUNUYVOTVWHUAJOZUYVLVWEVWHUATVYMUNUYVPTVWGUAJOZUDJUBUYVLVW
    GUATUDUPUYVQUYVJUDUYVQTVWFUAJOZVIJUBUYVJVWFUATVIUPUYVRUYVIVIUYVRTVXRUAJOZUYVIVWFVXRUATVYLUNUYVST
    VXGUAJOZUYVIVXRVXGUATVYKUNUYVTTVXDUAJOZTVXFUAJOZULUYVIVXDVXFUATUQUYWAVXDUYWBUYVHVXDUATVAZUYWBTVW
    KUAJOZUYUMIUYVHVWKVXEUATUSUYWDVWKUYUMUXYHVWKUATVAUYUNVBVCVDVCVCVCVGVCVGVCVCVCZUNUYVNUDUXYFUWDUXY
    HIZULZVIJUBZUAJUBZRJOZUXYMUYVLUYWIRUDUYVJUYWHUDUAUAUYVKOUAUYVIUDJOZVIJUBUYWHUYVIUDUAVIUPUYWKUYWG
    VIUYWKUAUWVKOZUAUYVHUDJOZULUYWGVXDUYVHUDUAUQUYWLUXYFUYWMUYWFUDVIUAGURUYWMUAVWKUDJOZUAUXYHUDJZOZI
    UYWFVWKUXYHUDUAUSUYWNUWDUYWPUXYHUDUARUTUXYHUDUAVAVBVCVDVCVGVCVHUNUYWJUDUYWHRJOZUAJUBUXYMUYWHRUDU
    AUPUYWQUXYKUAUYWQUDUYWGRJOZVIJUBUXYKUYWGRUDVIUPUYWRUXYJVIUYWRUDUXYFRJOZUDUYWFRJOZULUXYJUXYFUYWFR
    UDUQUYWSUXYFUYWTUXYIUXYFRUDVAUYWTUDUWDRJOZUDUXYHRJZOZIUXYIUWDUXYHRUDUSUYXAUXYGUYXCUXYHRUDUAVFUXY
    HRUDVAVBVCVDVCVGVCVGVCVCVCVKVCVGVCVKVCVCVJVCVBUXYEVLVMWRXMXMUUAYFUUKXNXNYTYEXNUGYTSTYDNOZSJUBZTJ
    UBZYEYRUYXETYQUYXDSYQSTYCCJZOZDJOZUYXDYQYHUXTIZTUAHZSRHZIZUCZRJUBZUAJZUBZUYXIYQUVYCUYXQUVYEUVYCU
    VYIUYXQUVYKUVYIYHRXWQOZIZUWUEUYXLIZUCZRJZUBZWCJUBZUYXQUVYGUYYCWCUVYGUWUGWDJUBZUYYCUVYFUWUGWDUVYF
    UWUAUWUGUWUCUWWNVCVGUYYCUYYEUYYAUWUGRWDWDUYYBOWDUYXSRJOZWDUYXTRJOZUCUWUGUYXSUYXTRWDWPUYYFUWUDUYY
    GUWUFUYYFWDUWVDOZWDUYXRRJOZIUWUDYHUYXRRWDUSUYYHYHUYYIXXHYHRWDVARWDXWQVEVBVCUYYGWDUWUERJOZWDUYXLR
    JZOZIUWUFUWUEUYXLRWDUSUYYJUWUEUYYLUUWAUWUERWDVARWDSVFVBVCVLVCVHVJVCVGUYXQUYYDUYXOUYYCUAWCWCUYXPO
    WCUYXNUAJOZRJUBUYYCUYXNUAWCRUPUYYMUYYARUYYMWCUYXJUAJOZWCUYXMUAJOZUCUYYAUYXJUYXMUAWCWPUYYNUYXSUYY
    OUYXTUYYNWCUWVGOZWCUXTUAJOZIUYXSYHUXTUAWCUSUYYPYHUYYQUYXRYHUAWCVAUARWCGURVBVCUYYOWCUYXKUAJOZWCUY
    XLUAJZOZIUYXTUYXKUYXLUAWCUSUYYRUWUEUYYTUYXLUAWCTVFUYXLUAWCVAVBVCVLVCVGVCVHVJVCVCVCUYXIUYXQUYXISD
    YGOZUWCIZUYXKDSHZIZUCZSJZUBZUAJUBZDJOZUYXQUYXHVUUHDSUYXHTTRTXRNOZRTYBNOZUCZRJKZQZCJZOZVUUHYCVUUN
    CTTRXRYBWOZUNVUUPTSUAVUUMNOZSJUBZUAJUBZCJZOZVUUHVUUNVUUTCTUASVUUMUOZUNVUVBTVUUSCJZOZUAJUBVUUHVUU
    SCTUAUPVUVEVUUGUAVUVETVUURCJZOZSJUBVUUGVUURCTSUPVUVGVUUESVUVGTSUAVUULTJOZRJOZCJZOZVUUEVUURVUVICT
    VUULTRUASUKZUNVUVKTXOUWCIZCUAHZVUUCIZUCZCJZOZVUUEVUVIVUVPCTVUVISXOUXTIZVUVNDRHZIZUCZRJOZVUVPVUVH
    VUWBRSVUVHUAVUUJTJOZUAVUUKTJOZUCVUWBVUUJVUUKTUAWPVUWDVUVSVUWEVUWAVUWDUARTXQEJOZFJOZTJOZVUVSVUUJV
    UWGTUAXQEFTRUKUNVUWHUAXOUWLIZTJOZVUVSVUWGVUWITUAVUWGRXOFYGOZIZFJOZVUWIVUWFVUWLFRVUWFTXOEJOZTXPEJ
    ZOZIVUWLXOXPETUSVUWNXOVUWPVUWKXOETVAEFTGURVBVCUNVUWMRXOFJOZRVUWKFJOZIVUWIXOVUWKFRUSVUWQXOVUWRUWL
    XOFRVAFRYGVEVBVCVCUNVUWJUAXOTJOZUYFIVUVSXOUWLTUAUSVUWSXOUYFUXTXOTUAVAUYHVBVCVCVCVUWEUARTYAEJOZFJ
    OZTJOZVUWAVUUKVUXATUAYAEFTRUKUNVUXBUACTHZVUVTIZTJOZVUWAVUXAVUXDTUAVUXARVUXCXTIZFJOZVUXDVUWTVUXFF
    RVUWTTXSEJOZTXTEJOZIVUXFXSXTETUSVUXHVUXCVUXIXTETCVFXTETVAVBVCUNVUXGRVUXCFJOZRXTFJOZIVUXDVUXCXTFR
    USVUXJVUXCVUXKVUVTVUXCFRVAFRDVFVBVCVCUNVUXEUAVUXCTJOZUAVUVTTJOZIVUWAVUXCVUVTTUAUSVUXLVUVNVUXMVUV
    TTUACVFVUVTTUAVAVBVCVCVCVLVCUNVUWCSVUVSRJOZSVUWARJOZUCVUVPVUVSVUWARSWPVUXNVUVMVUXOVUVOVUXNSXORJO
    ZVUFIVUVMXOUXTRSUSVUXPXOVUFUWCXORSVAVUHVBVCVUXOSVUVNRJOZSVUVTRJOZIVUVOVUVNVUVTRSUSVUXQVUVNVUXRVU
    UCVUVNRSVARSDVFVBVCVLVCVCZUNVUVRTVUVMCJZOZTVUVOCJZOZUCVUUEVUVMVUVOCTWPVUYAVUUBVUYCVUUDVUYATXOCJZ
    OZTUWCCJZOZIVUUBXOUWCCTUSVUYEVUUAVUYGUWCCDTGURUWCCTVAVBVCVUYCTVUVNCJZOZTVUUCCJZOZIVUUDVUVNVUUCCT
    USVUYIUYXKVUYKVUUCCTUAUTVUUCCTVAVBVCVLVCVCVCVGVCVGVCVCVCUNVUUISVUUGDJOZUAJUBUYXQVUUGDSUAUPVUYLUY
    XOUAVUYLSVUUAUXTIZUYXKVUVTIZUCZRJUBZDJOZUYXOVUUGVUYPDSVUUEVUYOSRRVUUFORVUUBSJOZRVUUDSJOZUCVUYOVU
    UBVUUDSRWPVUYRVUYMVUYSVUYNVUYRRVUUASJOZRXWMOZIVUYMVUUAUWCSRUSVUYTVUUAVVUAUXTVUUASRVASRUWBVEVBVCV
    UYSRUYXKSJOZRVUUCSJOZIVUYNUYXKVUUCSRUSVVUBUYXKVVUCVUVTUYXKSRVASRDVFVBVCVLVCVHUNVUYQSVUYODJOZRJUB
    UYXOVUYODSRUPVVUDUYXNRVVUDSVUYMDJOZSVUYNDJOZUCUYXNVUYMVUYNDSWPVVUEUYXJVVUFUYXMVVUESVUUADJOZSUXTD
    JOZIUYXJVUUAUXTDSUSVVUGYHVVUHUXTDSYGVEUXTDSVAVBVCVVUFSUYXKDJOZSVUVTDJOZIUYXMUYXKVUVTDSUSVVUIUYXK
    VVUJUYXLUYXKDSVADSRUTVBVCVLVCVGVCVCVGVCVCVJVCUYXDUYXIYCCDTSUKVJVCVGVGYEUYXFTSYDUOVJVCVBVLVMXMYFW
    NWUOYFXNUCYFWUPUCYFYFXNYFUFZXNYEWGVPYFYFXNWUPYFUGZRUAGUHVLVMYFUVWLUEZIZXMUCYFWNWUOOZIZXMUCXMVVUN
    WSUVWLYFVVUMVNVVUNWSUVUJOZIZUUJUCVVUNWSUVWLOZIZXMUCVVURGCCWNHZUUCIZDJKZLZUAJZUEZUUJVVURGCVVVAXHI
    ZDJKZLZBJZUEZUCVVURVVVFUCVVURGCVVVADWSHZIZDJKZLZVVVKVVURGRRWNHZUAWSHZIZUAJKZLZUCVVURVVVOUCVVURUD
    VIGVVVSVVURVXDUDWNHZVIWSHZIZULZUCVVURVXDVIUDVVVSNOZULZUCVXDVVWCVVURVVURVXDIZVVWCUCVVURVXDVVWCUCU
    CVXDVVUQIZVVWCVVWGVVWGEVXDXPIZFJKZEUDEHZVIFHZIZFJKZPZVVWHVVWCUCZVVWGYEVVWOVVWGYFYEVVWGVVURYFVVUR
    VXDWGZVVURVVUNYFVVUNVVUQWGVVUNYFYFYFVVUMWGVVUKVPVPVPXNYEVNVPYEVIUDYDNOZUCYEVVWOUCUDVIYDWTYEYEVVW
    RVVWOYEUGVVWRVIUDUYXGOZDJOZVVWOYCCDUDVIUKVVWTVXDUWCIZUDUAHZVISHZIZUCZSJUBZUAJZUBZVVWOVVWTVIDVWIO
    ZUWCIZVVXBVUUCIZUCZSJUBZUAJUBZDJOZVVXHVVWSVVXNDVIVVWSUDVUUOOZVVXNYCVUUNCUDVUUQUNVVXPUDVUVAOZVVXN
    VUUNVUUTCUDVUVCUNVVXQUDVUVDOZUAJUBVVXNVUUSCUDUAUPVVXRVVXMUAVVXRUDVUVFOZSJUBVVXMVUURCUDSUPVVXSVVX
    LSVVXSUDVUVJOZVVXLVUURVUVICUDVUVLUNVVXTUDVUVQOZVVXLVUVIVUVPCUDVUXSUNVVYAUDVUXTOZUDVUYBOZUCVVXLVU
    VMVUVOCUDWPVVYBVVXJVVYCVVXKVVYBUDVUYDOZUDVUYFOZIVVXJXOUWCCUDUSVVYDVVXIVVYEUWCCDUDGURUWCCUDVAVBVC
    VVYCUDVUYHOZUDVUYJOZIVVXKVUVNVUUCCUDUSVVYFVVXBVVYGVUUCCUDUAUTVUUCCUDVAVBVCVLVCVCVCVGVCVGVCVCVCUN
    VVXOVIVVXMDJOZUAJUBVVXHVVXMDVIUAUPVVYHVVXFUAVVYHVIVVXLDJOZSJUBVVXFVVXLDVISUPVVYIVVXESVVYIVIVVXJD
    JOZVIVVXKDJOZUCVVXEVVXJVVXKDVIWPVVYJVVXAVVYKVVXDVVYJVIVVXIDJOZVIUWCDJOZIVVXAVVXIUWCDVIUSVVYLVXDV
    VYMUWCDVIVWIVEUWCDVIVAVBVCVVYKVIVVXBDJOZVIVUUCDJOZIVVXDVVXBVUUCDVIUSVVYNVVXBVVYOVVXCVVXBDVIVADVI
    SUTVBVCVLVCVGVCVGVCVCVVXHUASUAVVWJNOZSUAVVWNNOZUCZSJKZQZVVWOVVXHRTVVYSNOZRJUBZTJUBZVVYTVVXHVXDYH
    IZUDTHZVVXCIZUCZSJZUBZTJUBVWUCVVXFVWUIUATTVVXGOTVVXEUAJOZSJUBVWUIVVXEUATSUPVWUJVWUGSVWUJTVVXAUAJ
    OZTVVXDUAJOZUCVWUGVVXAVVXDUATWPVWUKVWUDVWULVWUFVWUKUYWAVVHIVWUDVXDUWCUATUSUYWAVXDVVHYHUYWCVVJVBV
    CZVWULTVVXBUAJZOZTVVXCUAJOZIVWUFVVXBVVXCUATUSVWUOVWUEVWUPVVXCUATUDVFZVVXCUATVAVBVCZVLVCVGVCVHVWU
    IVWUBTVWUIVXDUWLIZVWUEVIRHZIZUCZRJUBVWUBVWUGVWVBSRRVWUHOZRVWUDSJOZRVWUFSJOZUCVWVBVWUDVWUFSRWPVWV
    DVWUSVWVEVWVAVWVDRVXDSJOZXVCIVWUSVXDYHSRUSVWVFVXDXVCUWLVXDSRVAZXVDVBVCVWVERVWUESJOZRVVXCSJOZIVWV
    AVWUEVVXCSRUSVWVHVWUEVWVIVWUTVWUESRVAZSRVIVFVBVCZVLVCZVHVWVBVWUARVWVBRTVVYRUAJOZSJOZVWUAVWVNVWVB
    VWVNVWVCVWVBVWVMVWUGSRVWVMTVVYPUAJOZTVVYQUAJOZUCVWUGVVYPVVYQUATWPVWVOVWUDVWVPVWUFVWVOTSUAVVWIEJZ
    OZFJOZUAJOZVWUDVVYPVWVSUATVVWIEFUASUKUNVWVTVWUKVWUDVWVSVVXAUATVWVSSVXDFUWBOZIZFJOZVVXAVWVRVWWBFS
    VWVRUAVXDEJZOZUAVUWOOZIVWWBVXDXPEUAUSVWWEVXDVWWFVWWAVXDEUAVAEFUAGURVBVCUNVWWCSVXDFJZOZSVWWAFJOZI
    VVXAVXDVWWAFSUSVWWHVXDVWWIUWCVXDFSVAFSUWBVEVBVCVCUNVWUMVCVCVWVPTSUAVVWMEJZOZFJOZUAJOZVWUFVVYQVWW
    LUATVVWMEFUASUKUNVWWMVWULVWUFVWWLVVXDUATVWWLSVVXBVVWLIZFJOZVVXDVWWKVWWNFSVWWKUAVVWKEJZOZUAVVWLEJ
    ZOZIVWWNVVWKVVWLEUAUSVWWQVVXBVWWSVVWLEUAUDVFVVWLEUAVAVBVCUNVWWOSVVXBFJOZSVVWLFJZOZIVVXDVVXBVVWLF
    SUSVWWTVVXBVWXBVVXCVVXBFSVAFSVIVFVBVCVCUNVWURVCVCVLVCUNVWVLVCVJVWUAVWVNVVYRUASTRUKVJVCVGVCVGVCVV
    YTVWUCTRVVYSUOVJVCVVWOVVYTUASVVWJVVWNWOVJVCVCVCVLVMVPVVWOWSWNVVWJNOZWSWNVVWNNOZUCZUCVVWOVVWPUCWN
    WSVVWJVVWNXAVVWOVVWOVWXEVVWPVVWOUGVWXCVVWHVWXDVVWCVWXCWSWNVWVQOZFJOZVVWHVVWIEFWNWSUKVWXGWSVXDFUV
    UJOZIZFJOZVVWHVWXFVWXIFWSVWXFWNVWWDOZWNVUWOOZIVWXIVXDXPEWNUSVWXKVXDVWXLVWXHVXDEWNVAEFWNGURVBVCUN
    VWXJWSVWWGOZWSVWXHFJOZIVVWHVXDVWXHFWSUSVWXMVXDVWXNVVUQVXDFWSVAFWSUVUJVEVBVCVCVCVWXDWSWNVWWJOZFJO
    ZVVWCVVWMEFWNWSUKVWXPWSVVWAVVWLIZFJOZVVWCVWXOVWXQFWSVWXOWNVWWPOZWNVWWROZIVWXQVVWKVVWLEWNUSVWXSVV
    WAVWXTVVWLEWNUDVFVVWLEWNVAVBVCUNVWXRWSVVWAFJOZWSVWXAOZIVVWCVVWAVVWLFWSUSVWYAVVWAVWYBVVWBVVWAFWSV
    AFWSVIVFVBVCVCVCVLVLVMVPVVWGVXDVVUQVVURVXDVNVVWGVVURVVUQVVWQVVUNVVUQVNZVPVSXBVVURVXDVVWCWKWLVVUR
    VVWCIZVXDUCVVURVVWCVXDUCUCWSVWIOZVXDVWYDWSVIHZVWYEVXDUCZVWYDVWYFVWYGUCVWYDWSVIVWIXCVRVVWBVWYFVWY
    DVVWBVWYFULVWYDVIWSWIVRVWYDVVWCVVWBVVURVVWCVNZVVWAVVWBVNVPWHXBVVUQVWYEVWYDWNUDHZVVUQVWYEUCZVWYDV
    WYIVWYJUCZVWYDVWYIWNWSYGOTJZOZUDVWYLOZUCZUCVWYKWNUDVWYLXCVWYIVWYIVWYOVWYJVWYIUGVWYMVVUQVWYNVWYET
    WSWNGURTWSUDGURVLVLVMVRVVWAVWYIVWYDVVWAVWYIULVWYDUDWNWIVRVWYDVVWCVVWAVWYHVVWAVVWBWGVPWHXBVWYDVVU
    RVVUQVVURVVWCWGVWYCVPXBXBVVURVVWCVXDWKWLXDVVURVVURVVWDVVWFVVURUGZVXDVXDVVWCVVWEWVIVVWCVIUDVVVRRJ
    ZOZUAJOZVVWEVWYSVVWCVWYSVIVVWAVVVQIZUAJOZVVWCVWYRVWYTUAVIVWYRUDVVVPRJZOZUDVVVQRJZOZIVWYTVVVPVVVQ
    RUDUSVXUCVVWAVXUEVVVQRUDWNUTVVVQRUDVAVBVCUNVXUAVIVVWAUAJZOZVIVVVQUAJZOZIVVWCVVWAVVVQUAVIUSVXUGVV
    WAVXUIVVWBVVWAUAVIVAUAVIWSUTVBVCVCVJVVWEVWYSVVVRRUAUDVIUKVJVCVDVLVMXEVVURVVURVVVTVVVOVWYPVVVTTYH
    STVVVSNOZULZSJKZQZVVVOTSGVVVSUMVXUMVIUDVXULNOZVIJUBZUDJZUBZVVVOUDVIVXULUOVXUQUDVXDVIUDVVVNNOZULZ
    VIJKZQZVVVOVXUQSTVXUTNOZSJUBZTJZUBZVXVAVXUQXWRUVUMSWSHZIZULZSJZUBZWCJUBZVXVEVXUQUWUIUVUMVVWBIZUL
    ZVIJUBZWCJUBVXVKVXUOVXVNUDWCWCVXUPOWCVXUNUDJOZVIJUBVXVNVXUNUDWCVIUPVXVOVXVMVIVXVOWCVIUDVXUKTJOZS
    JOZUDJOZVXVMVXUNVXVQUDWCVXUKTSUDVIUKUNVXVRWCVVWDUDJOZVXVMVXVQVVWDUDWCVXVQVIVWJVVWAVXVFIZULZSJOZV
    VWDVXVPVXWASVIVXVPVWRUDVXUJTJOZULVXWAYHVXUJTUDUQVWRVWJVXWCVXVTVWTVXWCUDSTVWYQOZUAJOZTJOZVXVTVXUJ
    VXWETUDVVVRRUATSUKUNVXWFUDUVYMVXVFIZTJZOZVXVTVXWEVXWGTUDVXWESUVYMVVVQIZUAJOZVXWGVXWDVXWJUASVXWDT
    VXUBOZTVXUDOZIVXWJVVVPVVVQRTUSVXWLUVYMVXWMVVVQRTWNUTVVVQRTVAVBVCUNVXWKSUVYMUAJOZSVXUHOZIVXWGUVYM
    VVVQUASUSVXWNUVYMVXWOVXVFUVYMUASVAUASWSUTVBVCVCUNVXWIUDUWXHOZUDVXVFTJZOZIVXVTUVYMVXVFTUDUSVXWPVV
    WAVXWRVXVFTUDWNUTVXVFTUDVAVBVCVCVCVDVCUNVXWBVXJVIVXVTSJOZULVVWDVWJVXVTSVIUQVXJVXDVXWSVVWCVXLVXWS
    VIVVWASJOZVIVXVFSJZOZIVVWCVVWAVXVFSVIUSVXWTVVWAVXXBVVWBVVWASVIVASVIWSUTZVBVCVDVCVCUNVXVSUWVLWCVV
    WCUDJZOZULVXVMVXDVVWCUDWCUQUWVLUWUIVXXEVXVLUWVMVXXEWCVVWAUDJZOZWCVVWBUDJZOZIVXVLVVWAVVWBUDWCUSVX
    XGUVUMVXXIVVWBUDWCWNUTVVWBUDWCVAVBVCVDVCVCVCVGVCVHVXVNVXVJWCVXVJVXVNVXVHVXVMSVIVIVXVIOVIUVUCOZVI
    VXVGSJOZULVXVMXWRVXVGSVIUQVXXJUWUIVXXKVXVLSVIXWQVEVXXKVIUVUMSJOZVXXBIVXVLUVUMVXVFSVIUSVXXLUVUMVX
    XBVVWBUVUMSVIVAVXXCVBVCVDVCVHVJVGVCVXVEVXVKVXVCVXVJTWCWCVXVDOWCVXVBTJOZSJUBVXVJVXVBTWCSUPVXXMVXV
    HSVXXMWCSTVXUSUDJOZVIJOZTJOZVXVHVXVBVXXOTWCVXUSUDVITSUKUNVXXPWCYHVXWGULZTJOZVXVHVXXOVXXQTWCVXXOS
    VIYGOZUVYMVVWBIZULZVIJOZVXXQVXXNVXYAVISVXXNTUWVKOZTVXURUDJOZULVXYAVXDVXURUDTUQVXYCVXXSVXYDVXXTUD
    VITGURVXYDTVIUDVVVMCJZOZDJOZUDJOZVXXTVXURVXYGUDTVVVMCDUDVIUKUNVXYHTVXXDOZVXXTVXYGVVWCUDTVXYGVIVV
    WAVVVLIZDJOZVVWCVXYFVXYJDVIVXYFUDVVVACJZOZUDVVVLCJZOZIVXYJVVVAVVVLCUDUSVXYMVVWAVXYOVVVLCUDWNUTVV
    VLCUDVAVBVCUNVXYKVIVVWADJOZVIVVVLDJZOZIVVWCVVWAVVVLDVIUSVXYPVVWAVXYRVVWBVVWADVIVADVIWSUTVBVCVCUN
    VXYITVXXFOZTVXXHOZIVXXTVVWAVVWBUDTUSVXYSUVYMVXYTVVWBUDTWNUTVVWBUDTVAVBVCVCVCVDVCUNVXYBSVXXSVIJOZ
    SVXXTVIJOZULVXXQVXXSVXXTVISUQVYUAYHVYUBVXWGVISYGVEVYUBSUVYMVIJOZSVVWBVIJOZIVXWGUVYMVVWBVISUSVYUC
    UVYMVYUDVXVFUVYMVISVAVISWSUTVBVCVDVCVCUNVXXRUWXEWCVXWHOZULVXVHYHVXWGTWCUQUWXEXWRVYUEVXVGUWXGVYUE
    UWXIWCVXWQOZIVXVGUVYMVXVFTWCUSUWXIUVUMVYUFVXVFUWXKVXVFTWCVAVBVCVDVCVCVCVGVCVHVJVCVXVAVXVETSVXUTU
    OVJVCVVVOVXVAUDVIGVVVNUMVJVCVCVCVLVMWSVVVJOZVVVKUCVVVOVVVKUCWSVVVJWAVYUGVVVOVVVKVVVKVYUGUWCUAWNH
    ZVXVFIZULZSJUBZUAJZUBZVVVOVYUGWSTUWLRTVVVHNOZULZRJKZQZBJZOZVYUMVVVIVYUQBWSTRGVVVHUMZUNVYUSWSSUAV
    YUPNOZSJUBZUAJZUBZBJZOZVYUMVYUQVYVDBWSUASVYUPUOZUNVYVFWSVYVBBJOZUAJUBVYUMVYVBBWSUAUPVYVHVYUKUAVY
    VHWSVYVABJOZSJUBVYUKVYVABWSSUPVYVIVYUJSVYVIWSSUAVYUOTJOZRJOZBJOZVYUJVYVAVYVKBWSVYUOTRUASUKZUNVYV
    LWSUWCVYUHUWEIZULZBJOZVYUJVYVKVYVOBWSVYVKSUXTVYUHUYAIZULZRJOZVYVOVYVJVYVRRSVYVJUYFUAVYUNTJOZULVY
    VRUWLVYUNTUAUQUYFUXTVYVTVYVQUYHVYVTUARTVVVGCJOZDJOZTJOZVYVQVYUNVYWBTUAVVVGCDTRUKUNVYWCUAUVYMUYAI
    ZTJOZVYVQVYWBVYWDTUAVYWBRUVYMXHIZDJOZVYWDVYWAVYWFDRVYWATVXYLOZUYRIVYWFVVVAXHCTUSVYWHUVYMUYRXHCTW
    NUTZUYSVBVCUNVYWGRUVYMDJOZVUAIVYWDUVYMXHDRUSVYWJUVYMVUAUYAUVYMDRVAZVUBVBVCVCUNVYWEUAUWXHOZVUDIVY
    VQUVYMUYATUAUSVYWLVYUHVUDUYATUAWNUTVUEVBVCVCVCVDVCUNVYVSVUFSVYVQRJOZULVYVOUXTVYVQRSUQVUFUWCVYWMV
    YVNVUHVYWMSVYUHRJOZVUJIVYVNVYUHUYARSUSVYWNVYUHVUJUWEVYUHRSVAVUKVBVCVDVCVCZUNVYVPWSUWCBJZOZWSVYVN
    BJOZULVYUJUWCVYVNBWSUQVYWQUWCVYWRVYUIUWCBWSVAVYWRWSVYUHBJOZWSVVSOZIVYUIVYUHUWEBWSUSVYWSVYUHVYWTV
    XVFVYUHBWSVABWSSVFVBVCVDVCVCVCVGVCVGVCVCVCVYUMUAUWCSUAVVVNNOZULZSJKZQZVVVOVYUMRTVYXCNOZRJUBZTJUB
    ZVYXDVYUMVXXQSJZUBZTJUBVYXGVYUKVYXIUATTVYULOTVYUJUAJOZSJUBVYXIVYUJUATSUPVYXJVXXQSVYXJVVHTVYUIUAJ
    OZULVXXQUWCVYUIUATUQVVHYHVYXKVXWGVVJVYXKTVYUHUAJZOZTVXVFUAJOZIVXWGVYUHVXVFUATUSVYXMUVYMVYXNVXVFU
    ATWNUTVXVFUATVAVBVCZVDVCVGVCVHVYXIVYXFTVYXIUWLUVYMRWSHZIZULZRJUBVYXFVXXQVYXRSRRVYXHOZXVCRVXWGSJO
    ZULVYXRYHVXWGSRUQXVCUWLVYXTVYXQXVDVYXTRUVYMSJOZRVXXAOZIVYXQUVYMVXVFSRUSVYYAUVYMVYYBVYXPUVYMSRVAS
    RWSUTVBVCVDVCZVHVYXRVYXERVYXRRTVYXBUAJOZSJOZVYXEVYYEVYXRVYYEVYXSVYXRVYYDVXXQSRVYYDVVHTVYXAUAJOZU
    LVXXQUWCVYXAUATUQVVHYHVYYFVXWGVVJVYYFTSUAVXYEOZDJOZUAJOZVXWGVYXAVYYHUATVVVMCDUASUKUNVYYIVYXKVXWG
    VYYHVYUIUATVYYHSVYUHVVVLIZDJOZVYUIVYYGVYYJDSVYYGUAVXYLOZUAVXYNOZIVYYJVVVAVVVLCUAUSVYYLVYUHVYYMVV
    VLCUAWNUTVVVLCUAVAVBVCUNVYYKSVYUHDJOZSVXYQOZIVYUIVYUHVVVLDSUSVYYNVYUHVYYOVXVFVYUHDSVADSWSUTVBVCV
    CUNVYXOVCVCVDVCUNVYYCVCVJVYXEVYYEVYXBUASTRUKVJVCVGVCVGVCVYXDVYXGTRVYXCUOVJVCVVVOVYXDUASGVVVNUMVJ
    VCVCVVVKUGVLVMVPVVURVVURVVVKVVVFVWYPVVVKUAVVVJOZUIZUAJZUBZUIZVVVFUAVVVJUJVYYTTVVVEOZUIZTJUBZUIZV
    VVFVYYSWUUCVYYSVWJVVWASTHZIZULZSJUBZUDJZUBZUIZTJUBWUUCVYYQWUUKUATTVYYROTVYYPUAJOZUIWUUKVYYPUATWB
    WUULWUUJWUULTVWJVVWAYNIZULZSJUBZUDJUBZUAJOZWUUJVYYPWUUPUATVYYPUAVYUROZWUUPVVVIVYUQBUAVYUTUNWUURU
    AVYVEOZWUUPVYUQVYVDBUAVYVGUNWUUSUAVWJVVWAUWEIZULZSJUBZUDJUBZBJOZWUUPVYVDWUVCBUAVYVBWUVBUAUDUDVYV
    COUDVYVAUAJOZSJUBWUVBVYVAUAUDSUPWUVEWUVASWUVEUDVYVKUAJOZWUVAVYVAVYVKUAUDVYVMUNWUVFUDVYVOUAJOZWUV
    AVYVKVYVOUAUDVYWOUNWUVGUDVVGOZUDVYVNUAJOZULWUVAUWCVYVNUAUDUQWUVHVWJWUVIWUUTUASUDGURZWUVIUDVYXLOZ
    UDVVLOZIWUUTVYUHUWEUAUDUSWUVKVVWAWUVLUWEUAUDWNUTUWEUAUDVAVBVCVDVCVCVCVGVCVHUNWUVDUAWUVBBJOZUDJUB
    WUUPWUVBBUAUDUPWUVMWUUOUDWUVMUAWUVABJOZSJUBWUUOWUVABUASUPWUVNWUUNSWUVNUAVWJBJOZUAWUUTBJOZULWUUNV
    WJWUUTBUAUQWUVOVWJWUVPWUUMVWJBUAVAWUVPUAVVWABJOZVVTIWUUMVVWAUWEBUAUSWUVQVVWAVVTYNVVWABUAVAVWAVBV
    CVDVCVGVCVGVCVCVCVCUNWUUQTWUUOUAJOZUDJUBWUUJWUUOUATUDUPWUVRWUUHUDWUVRTWUUNUAJOZSJUBWUUHWUUNUATSU
    PWUVSWUUGSWUVSTVWJUAJOZTWUUMUAJOZULWUUGVWJWUUMUATUQWUVTVWJWUWAWUUFVWJUATVAWUWATVXUFOZTUUYBOZIWUU
    FVVWAYNUATUSWUWBVVWAWUWCWUUEVVWAUATVAUATSVFVBVCVDVCVGVCVGVCVCVKVCVHWUUKWUUBTWUUJWUUAWUUJUDWYJOZU
    UVKVWUEIZULZUDJZUBZSJZUBZWUUAWUUJUDYIOZVVVPVWUEIZULZUDJZUBZRJUBZWUWJWUUJXUKVVVPWUUEIZULZSJUBZRJU
    BWUWPWUUHWUWSUDRRWUUIORWUUGUDJOZSJUBWUWSWUUGUDRSUPWUWTWUWRSWUWTRVWJUDJOZRWUUFUDJOZULWUWRVWJWUUFU
    DRUQWUXAXUKWUXBWUWQUDSRGURWUXBRVXXFOZRWUUEUDJOZIWUWQVVWAWUUEUDRUSWUXCVVVPWUXDWUUEUDRWNUTWUUEUDRV
    AVBVCVDVCVGVCVHWUWSWUWORWUWOWUWSWUWMWUWRUDSSWUWNOSWUWKUDJOZSWUWLUDJOZULWUWRWUWKWUWLUDSUQWUXEXUKW
    UXFWUWQUDSYIVEWUXFSVVVPUDJOZSVWUEUDJZOZIWUWQVVVPVWUEUDSUSWUXGVVVPWUXIWUUEVVVPUDSVAUDSTUTVBVCVDVC
    VHVJVGVCWUWJWUWPWUWHWUWOSRRWUWIORWUWFSJOZUDJUBWUWOWUWFSRUDUPWUXJWUWMUDWUXJRWUWDSJOZRWUWESJOZULWU
    WMWUWDWUWESRUQWUXKWUWKWUXLWUWLSUDRGURWUXLRUVUHOZVWVHIWUWLUUVKVWUESRUSWUXMVVVPVWVHVWUESRWNUTVWVJV
    BVCVDVCVGVCVHVJVCWUUAWUWJWUUATTUWLRTVVVCNOZULZRJKZQZUAJOZWUWJVVVDWUXQUATTRGVVVCUMUNWUXRTUDSWUXPN
    OZUDJUBZSJUBZUAJOZWUWJWUXQWUYAUATSUDWUXPUOUNWUYBTWUXTUAJOZSJUBWUWJWUXTUATSUPWUYCWUWHSWUYCTWUXSUA
    JOZUDJUBWUWHWUXSUATUDUPWUYDWUWFUDWUYDTUDSWUXOTJOZRJOZUAJOZWUWFWUXSWUYFUATWUXOTRSUDUKUNWUYGTWUWDU
    UVKVVXBIZULZUAJOZWUWFWUYFWUYIUATWUYFUDWYRUUVKUXWIIZULZRJOZWUYIWUYEWUYLRUDWUYEXVFSWUXNTJOZULWUYLU
    WLWUXNTSUQXVFWYRWUYNWUYKXVGWUYNSRTVVVBCJOZDJOZTJOZWUYKWUXNWUYPTSVVVBCDTRUKUNWUYQSUVYMUXWIIZTJOZW
    UYKWUYPWUYRTSWUYPRUVYMUUCIZDJOZWUYRWUYOWUYTDRWUYOVYWHVYFIWUYTVVVAUUCCTUSVYWHUVYMVYFUUCVYWIVYGVBV
    CUNWVUAVYWJUXXCIWUYRUVYMUUCDRUSVYWJUVYMUXXCUXWIVYWKUXXDVBVCVCUNWUYSSUWXHOZUXXFIWUYKUVYMUXWITSUSW
    VUBUUVKUXXFUXWITSWNUTUXXGVBVCVCVCVDVCUNWUYMUDUXXHOZUDWUYKRJOZULWUYIWYRWUYKRUDUQWVUCWUWDWVUDWUYHR
    UDWYJVEWVUDUDUUVKRJOZUDUXXLOZIWUYHUUVKUXWIRUDUSWVUEUUVKWVUFVVXBUUVKRUDVARUDUAUTVBVCVDVCVCUNWUYJT
    WUWDUAJOZTWUYHUAJOZULWUWFWUWDWUYHUATUQWVUGWUWDWVUHWUWEWUWDUATVAWVUHTUUVKUAJOZVWUOIWUWEUUVKVVXBUA
    TUSWVUIUUVKVWUOVWUEUUVKUATVAVWUQVBVCVDVCVCVCVGVCVGVCVCVCVJZVCVKVGVCVKVVVFWUUDTVVVEUJVJZVCVCVLVMW
    NUUIOZUUJUCVVVFUUJUCWNUUIWAWVULVVVFUUJUUJWVULVXDVVWAUXYHIZULZVIJUBZUDJZUBZUIZTJUBZUIZVVVFWVULWNU
    YUTOZWVUTUUHUVNRWNVYOUNWVVAWNUYVBOZUIWVUTUVMRWNWBWVVBWVUSWVVBWNUYVDOZTJUBWVUSUVKRWNTUPWVVCWVURTW
    VVCWNUYVFOZUIWVURUVJRWNWBWVVDWVUQWVVDWNUYVMOZWVUQUVJUYVLRWNUYWEUNWVVEWNUYVJRJOZUDJUBWVUQUYVJRWNU
    DUPWVVFWVUOUDWVVFWNUYVIRJOZVIJUBWVUOUYVIRWNVIUPWVVGWVUNVIWVVGWNVXDRJZOZWNUYVHRJOZULWVUNVXDUYVHRW
    NUQWVVIVXDWVVJWVUMVXDRWNVAWVVJWNVWKRJZOZWNUYXBOZIWVUMVWKUXYHRWNUSWVVLVVWAWVVMUXYHRWNUDVFUXYHRWNV
    AVBVCVDVCVGVCVGVCVCVKVCVGVCVKVCVCWVUTWUUDVVVFWVUSWUUCWVURWUUBTWVUQWUUAWVUQWUWJWUUAWVUQUXWEUUVKUX
    YHIZULZVIJUBZSJUBWUWJWVUOWVVPUDSSWVUPOSWVUNUDJOZVIJUBWVVPWVUNUDSVIUPWVVQWVVOVIWVVQSUWVKOZSWVUMUD
    JOZULWVVOVXDWVUMUDSUQWVVRUXWEWVVSWVVNUDVISGURWVVSSVXXFOZSUYWOOZIWVVNVVWAUXYHUDSUSWVVTUUVKWVWAUXY
    HUDSWNUTUXYHUDSVAVBVCVDVCVGVCVHWVVPWUWHSWUWHWVVPWUWFWVVOUDVIVIWUWGOVIWUWDUDJOZVIWUWEUDJOZULWVVOW
    UWDWUWEUDVIUQWVWBUXWEWVWCWVVNUDVIWYJVEWVWCVIUUVKUDJOZVIWUXHOZIWVVNUUVKVWUEUDVIUSWVWDUUVKWVWEUXYH
    UUVKUDVIVAUDVITUTVBVCVDVCVHVJVGVCWVUJVCVKVGVKWVUKVCVCUUJUGVLVMVPVVURVVUTUUJXMVVUNVVUNVVUQVVUSVVU
    NUGVVUSVVUQUAWSUVUJVEVJVBUUJUVEXMVYPUVERTXLNOZRJZUEZTJZUEZXMUVEUAWVWIOZUIZUAJZUBZUIZWVWJUVDWVWNU
    VDRVWIOZUDSHZRTHZIZULZRJZUBZUDJUBZUIZTJUBZUIZUIZSJUBZWVWNUVDVXDWVWQVWUTIZULZVIJUBZUDJUBZUIZRJZUB
    ZUIZUIZSJUBWVXHUVBWVXQTSSUVCOSUVATJOZUIWVXQUVATSWBWVXRWVXPWVXRSVXDVWUFULZVIJUBZUDJUBZUIZSJZUBZUI
    ZTJOZWVXPUVAWVYETSUVATUYUTOZWVYEUUHUVNRTVYOUNWVYGTUYVBOZUIWVYEUVMRTWBWVYHWVYDWVYHTVXDVWKVVXCIZUL
    ZVIJUBZUDJUBZUIZSJUBZRJOZWVYDUVMWVYNRTUVKWVYMTSSUVLOSUVJTJOZUIWVYMUVJTSWBWVYPWVYLWVYPSUYVLTJOZWV
    YLUVJUYVLTSUYWEUNWVYQSUYVJTJOZUDJUBWVYLUYVJTSUDUPWVYRWVYKUDWVYRSUYVITJOZVIJUBWVYKUYVITSVIUPWVYSW
    VYJVIWVYSSVXDTJOZSUYVHTJOZULWVYJVXDUYVHTSUQWVYTVXDWWUAWVYIVXDTSVAZWWUASVWKTJOZSUXYHTJOZIWVYIVWKU
    XYHTSUSWWUCVWKWWUDVVXCVWKTSVATSVIVFVBVCVDVCVGVCVGVCVCVKVCVHUNWVYOTWVYMRJOZSJUBWVYDWVYMRTSUPWWUEW
    VYBSWWUETWVYLRJOZUIWVYBWVYLRTWBWWUFWVYAWWUFTWVYKRJOZUDJUBWVYAWVYKRTUDUPWWUGWVXTUDWWUGTWVYJRJOZVI
    JUBWVXTWVYJRTVIUPWWUHWVXSVIWWUHTWVVHOZTWVYIRJOZULWVXSVXDWVYIRTUQWWUIVXDWWUJVWUFVXDRTVAZWWUJTWVVK
    OZTVVXCRJOZIVWUFVWKVVXCRTUSWWULVWUEWWUMVVXCRTUDVFVVXCRTVAVBVCVDVCVGVCVGVCVKVCVGVCVCVKVCVCUNWVYFS
    WVYDTJOZUIWVXPWVYDTSWBWWUNWVXOWWUNSVXDVWVAULZVIJUBZUDJUBZUIZRJUBZTJOZWVXOWVYDWWUSTSWVYBWWURSRRWV
    YCORWVYASJOZUIWWURWVYASRWBWWVAWWUQWWVARWVXTSJOZUDJUBWWUQWVXTSRUDUPWWVBWWUPUDWWVBRWVXSSJOZVIJUBWW
    UPWVXSSRVIUPWWVCWWUOVIWWVCVWVFVWVEULWWUOVXDVWUFSRUQVWVFVXDVWVEVWVAVWVGVWVKVDVCVGVCVGVCVKVCVHUNWW
    UTSWWURTJOZRJUBWVXOWWURTSRUPWWVDWVXMRWWVDSWWUQTJOZUIWVXMWWUQTSWBWWVEWVXLWWVESWWUPTJOZUDJUBWVXLWW
    UPTSUDUPWWVFWVXKUDWWVFSWWUOTJOZVIJUBWVXKWWUOTSVIUPWWVGWVXJVIWWVGWVYTSVWVATJOZULWVXJVXDVWVATSUQWV
    YTVXDWWVHWVXIWWUBWWVHSVWUETJZOZSVWUTTJOZIWVXIVWUEVWUTTSUSWWVJWVWQWWVKVWUTTSUDVFVWUTTSVAVBVCVDVCV
    GVCVGVCVKVCVGVCVCVKVCVCVKVCVHWVXQWVXGSWVXPWVXFWVXOWVXEWVXOVXDWVWQUXYHIZULZVIJUBZUDJUBZUIZTJUBWVX
    EWVXMWWVPRTTWVXNOTWVXLRJOZUIWWVPWVXLRTWBWWVQWWVOWWVQTWVXKRJOZUDJUBWWVOWVXKRTUDUPWWVRWWVNUDWWVRTW
    VXJRJOZVIJUBWWVNWVXJRTVIUPWWVSWWVMVIWWVSWWUITWVXIRJOZULWWVMVXDWVXIRTUQWWUIVXDWWVTWWVLWWUKWWVTTWV
    WQRJZOZTVWUTRJOZIWWVLWVWQVWUTRTUSWWWBWVWQWWWCUXYHWVWQRTVARTVIVFVBVCVDVCVGVCVGVCVKVCVHWWVPWVXDTWW
    VOWVXCWWVNWVXBUDWVXBWWVNWVWTWWVMRVIVIWVXAOVIWVWPRJOZVIWVWSRJOZULWWVMWVWPWVWSRVIUQWWWDVXDWWWEWWVL
    RVIVWIVEWWWEVIWWWAOZVIWVWRRJOZIWWVLWVWQWVWRRVIUSWWWFWVWQWWWGUXYHWVWQRVIVARVITUTVBVCVDVCVHVJVGVKV
    GVCVKVKVGVCWVWNWVXHWVWLWVXGUASSWVWMOSWVWKUAJOZUIWVXGWVWKUASWBWWWHWVXFWWWHSWVWPVVXBRSHZIZULZRJUBZ
    UDJUBZUIZSJZUBZUIZUAJOZWVXFWVWKWWWQUASWVWKUAUAWVWGOZUIZUAJZUBZUIZTJOZWWWQWVWHWWXCTUAUAWVWGUJUNWW
    XDUAWWXBTJOZUIWWWQWWXBTUAWBWWXEWWWPWWXEUAWVWPVWUEWWWIIZULZRJUBZUDJUBZUIZSJUBZTJOZWWWPWWXBWWXKTUA
    WWWTWWXJUASSWWXAOSWWWSUAJOZUIWWXJWWWSUASWBWWXMWWXIWWXMSVWJVWUEYNIZULZSJZUBZUDJUBZUAJOZWWXIWWWSWW
    XRUASWWWSUARTUVOOZBJOZRJOZWWXRWVWFWWYARUAXKABTRUKUNWWYBUAUWCUATHZUYXLIZULZSJUBZUAJZUBZRJOZWWXRWW
    YAWWYHRUAWWYARUWCWWYCUWEIZULZSJUBZUAJUBZBJOZWWYHWWXTWWYMBRWWXTTUWQOZWWYMXKUWPATUWSUNWWYOTUXCOZWW
    YMUWPUXBATUXEUNWWYPTUXFOZUAJUBWWYMUXAATUAUPWWYQWWYLUAWWYQTUXHOZSJUBWWYLUWTATSUPWWYRWWYKSWWYRTUXL
    OZWWYKUWTUXKATUXNUNWWYSTUXROZWWYKUXKUXQATVULUNWWYTTVUMOZTVUOOZULWWYKUWCUXPATUQWXUAUWCWXUBWWYJUWC
    ATVAWXUBTVUQOZTVUSOZIWWYJUXOUWEATUSWXUCWWYCWXUDUWEATUAVFUWEATVAVBVCVDVCVCVCVGVCVGVCVCVCUNWWYNRWW
    YLBJOZUAJUBWWYHWWYLBRUAUPWXUEWWYFUAWXUERWWYKBJOZSJUBWWYFWWYKBRSUPWXUFWWYESWXUFRVYWPOZRWWYJBJOZUL
    WWYEUWCWWYJBRUQWXUGUWCWXUHWWYDUWCBRVAWXUHRWWYCBJOZRVVSOZIWWYDWWYCUWEBRUSWXUIWWYCWXUJUYXLWWYCBRVA
    BRSVFVBVCVDVCVGVCVGVCVCUNWWYIUAVWJVWUEUYXLIZULZSJUBZUDJUBZRJOZWWXRWWYHWXUNRUAWWYFWXUMUAUDUDWWYGO
    UDWWYEUAJOZSJUBWXUMWWYEUAUDSUPWXUPWXULSWXUPWUVHUDWWYDUAJOZULWXULUWCWWYDUAUDUQWUVHVWJWXUQWXUKWUVJ
    WXUQUDWWYCUAJOZUDUYYSOZIWXUKWWYCUYXLUAUDUSWXURVWUEWXUSUYXLUAUDTUTUYXLUAUDVAVBVCVDVCVGVCVHUNWXUOU
    AWXUMRJOZUDJUBWWXRWXUMRUAUDUPWXUTWWXQUDWXUTUAWXULRJOZSJUBWWXQWXULRUASUPWXVAWWXOSWXVAUAVWJRJOZUAW
    XUKRJOZULWWXOVWJWXUKRUAUQWXVBVWJWXVCWWXNVWJRUAVAWXVCUAVWUERJOZUAUYYKOZIWWXNVWUEUYXLRUAUSWXVDVWUE
    WXVEYNVWUERUAVARUASVFVBVCVDVCVGVCVGVCVCVCVCUNWWXSSWWXQUAJOZUDJUBWWXIWWXQUASUDUPWXVFWWXHUDWXVFSWV
    WPVWUEUXWIIZULZRJUBZUAJOZWWXHWWXQWXVIUASWWXOWXVHSRRWWXPORVXIOZRWWXNSJOZULWXVHVWJWWXNSRUQWXVKWVWP
    WXVLWXVGSRVWIVEWXVLVWVHRVXNOZIWXVGVWUEYNSRUSVWVHVWUEWXVMUXWIVWVJSRUAUTVBVCVDVCVHUNWXVJSWXVHUAJOZ
    RJUBWWXHWXVHUASRUPWXVNWWXGRWXVNSWVWPUAJOZSWXVGUAJOZULWWXGWVWPWXVGUASUQWXVOWVWPWXVPWWXFWVWPUASVAZ
    WXVPSVWUEUAJOZSUXWIUAJOZIWWXFVWUEUXWIUASUSWXVRVWUEWXVSWWWIVWUEUASVAUASRVFVBVCVDVCVGVCVCVGVCVCVKV
    CVHUNWWXLUAWWXJTJOZSJUBWWWPWWXJTUASUPWXVTWWWNSWXVTUAWWXITJOZUIWWWNWWXITUAWBWXWAWWWMWXWAUAWWXHTJO
    ZUDJUBWWWMWWXHTUAUDUPWXWBWWWLUDWXWBUAWWXGTJOZRJUBWWWLWWXGTUARUPWXWCWWWKRWXWCUAWVWPTJOZUAWWXFTJOZ
    ULWWWKWVWPWWXFTUAUQWXWDWVWPWXWEWWWJWVWPTUAVAWXWEUAWWVIOZUAWWWITJOZIWWWJVWUEWWWITUAUSWXWFVVXBWXWG
    WWWITUAUDVFWWWITUAVAVBVCVDVCVGVCVGVCVKVCVGVCVCVKVCVCUNWWWRSWWWPUAJOZUIWVXFWWWPUASWBWXWHWVXEWXWHS
    WVWPVVXBWVWRIZULZRJUBZUDJUBZUIZTJUBZUAJOZWVXEWWWPWXWNUASWWWNWXWMSTTWWWOOTWWWMSJOZUIWXWMWWWMSTWBW
    XWPWXWLWXWPTWWWLSJOZUDJUBWXWLWWWLSTUDUPWXWQWXWKUDWXWQTWWWKSJOZRJUBWXWKWWWKSTRUPWXWRWXWJRWXWRTWVW
    PSJOZTWWWJSJOZULWXWJWVWPWWWJSTUQWXWSWVWPWXWTWXWIWVWPSTVAWXWTTVVXBSJOZTWWWISJOZIWXWIVVXBWWWISTUSW
    XXAVVXBWXXBWVWRVVXBSTVASTRVFVBVCVDVCVGVCVGVCVKVCVHUNWXWOSWXWMUAJOZTJUBWVXEWXWMUASTUPWXXCWVXDTWXX
    CSWXWLUAJOZUIWVXDWXWLUASWBWXXDWVXCWXXDSWXWKUAJOZUDJUBWVXCWXWKUASUDUPWXXEWVXBUDWXXESWXWJUAJOZRJUB
    WVXBWXWJUASRUPWXXFWVWTRWXXFWXVOSWXWIUAJOZULWVWTWVWPWXWIUASUQWXVOWVWPWXXGWVWSWXVQWXXGSVWUNOZSWVWR
    UAJOZIWVWSVVXBWVWRUASUSWXXHWVWQWXXIWVWRUASUDVFWVWRUASVAVBVCVDVCVGVCVGVCVKVCVGVCVCVKVCVCVKVCVHVJV
    CVKWVWJWVWOUAWVWIUJVJVCXMWVWJTRXLUHVJVCVCVLVMWRVVUNVVUPXMXMYFYFVVUMVVUOVVULVVUMTUVUJOZUIZTJUBZUI
    ZVVUOVVUMTUVWLOZUIZTJUBZUIWXXMTUVWLUJWXXPWXXLWXXOWXXKTWXXNWXXJUATUVUJVEVKVGVKVCVVUOWXXMVVUOWNWXD
    OZWXXMWUNWXCRWNWXFUNWXXQWNWXGOZUIWXXMWXBRWNWBWXXRWXXLWXXRWNWXIOZTJUBWXXLWWTRWNTUPWXXSWXXKTWXXSWN
    WXKOZUIWXXKWWSRWNWBWXXTWXXJWXXTWNWXNOWXXJWWSWXMRWNWXOUNRTWNGURVCVKVCVGVCVKVCVCVJVCVBUUKVLVMWRXF $.
$}

$( q14_131: PM *14.131, Vol. I (1910) p. 186: |- : (ix)(ph x) = (ix)(ps x) . <-> . (ix)(ps x) = (ix)(ph x). The description that stands first has the larger scope (p. 182), on each side. $)
${
  $d m ph $.
  $d m ps $.
  $d m v $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d ph v $.
  $d ph vb $.
  $d ps v $.
  $d ps vb $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d y z $.
  q14_131 $p |- ( ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) <-> ( desc2 ps ph ( \ y . ( \ z . ( y = z ) ) ) ) ) $=
    ( wident tlam tlam2 wdesc2 v.m v.x v.vb wfiff wa wex t2_08 desceq-to qsyl wi wap t3_27
    t3_26 qcomp desceq-from cv-refl v.v wb wall df-fiff bt-ident-l cv-iff cv-all0 cv-trans
    cv-and bt-and0 cv-red0 cv-ball00 bt-iff0 cv-bvac0 bt-ident-r cv-sym cv-imp cv-mp ded-ex
    qiffI )
    CDAABEBFGZHZDCVEHZVGVFICJKEJFZLZDVHLZMKFZVFVFVKNVFOJABCDKPQVFCJIEJFZLZDVLLZMZMZVGRVFIVKSZMZVGRVP
    VNVMMZVGVPVNVMVPVOVNVFVOTZVMVNTQVPVOVMVTVMVNUAQUBJABDCIUCQVPVRVGVGVFVFVOVQVFUDZVOUECSZUEIEZUFZUE
    FUGZUEDSZWCUFZUEFUGZMZVQVMWEVNWHVMWBUEVLSZUFZUEFUGWEUECVLUHWKWDUEWBWBWJWCWBUDJUEIUIZUJUKULZVNWFW
    JUFZUEFUGWHUEDVLUHWNWGUEWFWFWJWCWFUDWLUJUKULZUMVQWIVQIVIKFSZIVJKFSZMWIVIVJKIUNWPWEWQWHWPIWBUEVHS
    ZUFZUEFUGZKFSZWEVIWTKIUECVHUHUOXAIWSKFSZUEFUGWEWSKIUEUPXBWDUEXBIWBKFSZIWRKFSZUFWDWBWRKIUQXCWBXDW
    CWBKIURXDIUEKEZKFSWCWRXEKIJUEKUIUOKIUEUSULZUJULUKULULZWQIWFWRUFZUEFUGZKFSZWHVJXIKIUEDVHUHUOXJIXH
    KFSZUEFUGWHXHKIUEUPXKWGUEXKIWFKFSZXDUFWGWFWRKIUQXLWFXDWCWFKIURXFUJULUKULULZUMULUTULUMVGUDZVAVBVC
    VFVGIVJVIMKFZVGVGXONVGOJABDCKPQVGVSMZVFRVGIXOSZMZVFRXPVOVFXPVMVNXPVSVMVGVSTZVNVMTQXPVSVNXSVNVMUA
    QUBJABCDIUCQXPXRVFVFVGVGVSXQXNVSWHWEMZXQVNWHVMWEWOWMUMXQXTXQWQWPMXTVJVIKIUNWQWHWPWEXMXGUMULUTULU
    MWAVAVBVCVD $.
$}

$( q14_142: PM *14.142, Vol. I (1910) p. 187: |- : a = (ix)(ph x) . (ix)(ph x) = (ix)(ps x) . -> . a = (ix)(ps x). PM's a is the variable va, since a is a formula variable in the file. $)
${
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m va $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps $.
  $d n v $.
  $d n va $.
  $d n vb $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph v $.
  $d ph vb $.
  $d ps v $.
  $d ps vb $.
  $d v vb $.
  $d v x $.
  $d va y $.
  $d vb x $.
  $d y z $.
  q14_142 $p |- ( ( ( desc ph ( \ y . ( va = y ) ) ) /\ ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) ) -> ( desc ps ( \ y . ( va = y ) ) ) ) $=
    ( wident tlam wdesc tlam2 wdesc2 wa v.x v.m t2_08 t3_26 qsyl wfiff wi wap v.n v.vb wex
    t3_27 desceq-to qcomp q14_121 q13_17 desc-from cv-refl bt-ident-r cv-and cv-imp cv-mp v.v
    wb wall df-fiff bt-ident-l cv-iff cv-all0 cv-trans bt-and0 cv-red0 cv-ball00 bt-iff0
    cv-bvac0 cv-sym ded-ex ded-desc )
    DEAFAGZHZCVJHZCDAABFBGIJZKZLCVJMVNVNVLVNNZVLVMOPVNCLMFLGQZEMFZKZKZVKRVNVPMVJSZKZKZVKRVKVSTCLUAFL
    GZQZDWCQZKUAGZVSVMWFUBVSVNVMVSVNVNVNVROVOPVLVMUCPLABCDUAUDPVSCLTFLGZQZDWGQZKZKZVKRVSTWFSZKZVKRWK
    WIETFZKZVKWKWIWNWKWJWIVSWJUCZWHWIUCPWKVQMTFZKWNWKVQWQWKVSVQVSWJOZVSVRVQVNVRUCZVPVQUCPPWKVPWHKWQW
    KVPWHWKVSVPWRVSVRVPWSVPVQOPPWKWJWHWPWHWIOPUELCMTUFPUEEMTUGPUEWITVJSZKZVKRWOVKRLDVJTUHXAWOVKVKWIW
    IWTWNWIUIATEUJUKVKUIZULUMPWKWMVKVKVSVSWJWLVSUIWJUNCSZUNTFZUOZUNGUPZUNDSZXDUOZUNGUPZKZWLWHXFWIXIW
    HXCUNWGSZUOZUNGUPXFUNCWGUQXLXEUNXCXCXKXDXCUILUNTURZUSUTVAWIXGXKUOZUNGUPXIUNDWGUQXNXHUNXGXGXKXDXG
    UIXMUSUTVAUKWLXJWLTWDUAGSZTWEUAGSZKXJWDWEUATVBXOXFXPXIXOTXCUNWCSZUOZUNGUPZUAGSZXFWDXSUATUNCWCUQV
    CXTTXRUAGSZUNGUPXFXRUATUNVDYAXEUNYATXCUAGSZTXQUAGSZUOXEXCXQUATVEYBXCYCXDXCUATVFYCTUNUAFZUAGSXDXQ
    YDUATLUNUAURVCUATUNUJVAZUSVAUTVAVAXPTXGXQUOZUNGUPZUAGSZXIWEYGUATUNDWCUQVCYHTYFUAGSZUNGUPXIYFUATU
    NVDYIXHUNYITXGUAGSZYCUOXHXGXQUATVEYJXGYCXDXGUATVFYEUSVAUTVAVAUKVAVGVAUKXBULUMVHVSWBVKVKVNVNVRWAV
    NUIVPVPVQVTVPUIVTVQAMEUJVGUKUKXBULUMVI $.
$}

$( q14_144: PM *14.144, Vol. I (1910) p. 187: |- : (ix)(ph x) = (ix)(ps x) . (ix)(ps x) = (ix)(ch x) . -> . (ix)(ph x) = (ix)(ch x). $)
${
  $d ch m $.
  $d ch n $.
  $d ch v $.
  $d ch vb $.
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m v $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps $.
  $d n v $.
  $d n vb $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph v $.
  $d ph vb $.
  $d ps v $.
  $d ps vb $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d y z $.
  q14_144 $p |- ( ( ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) /\ ( desc2 ps ch ( \ y . ( \ z . ( y = z ) ) ) ) ) -> ( desc2 ph ch ( \ y . ( \ z . ( y = z ) ) ) ) ) $=
    ( wident tlam tlam2 wdesc2 wa v.m v.x v.vb wfiff wex t2_08 t3_26 qsyl desceq-to wi wap v.n
    t3_27 qcomp q14_121 only-ident desceq-from cv-refl v.v wb wall df-fiff bt-ident-l cv-iff
    cv-all0 cv-trans cv-and bt-and0 cv-red0 cv-ball00 bt-iff0 cv-bvac0 bt-ident-r cv-sym cv-imp
    cv-mp ded-ex )
    CEAABFBGHZIZCDVHIZDEVHIZJZKCLMFLGZNZDVMNZJMGZVLVJVPOVLVLVJVLPZVJVKQRLABCDMSRVLCLKFLGZNZDVRNZJZJZ
    VITVLKVPUAZJZVITVIWBUBVOEVMNZJMGZWBVKWFOWBVLVKWBVLVLVLWAQVQRVJVKUCRLABDEMSRWBDLUBFLGZNZEWGNZJZJZ
    VITWBUBWFUAZJZVITWKVSEVRNZJVIWKVSWNWKWBVSWBWJQZWBWAVSVLWAUCZVSVTQRRWKWIUBKFZJWNWKWIWQWKWJWIWBWJU
    CZWHWIUCRWKWHVTJWQWKWHVTWKWJWHWRWHWIQRWKWBVTWOWBWAVTWPVSVTUCRRUDLDUBKUERUDLEUBKUFRUDLABCEKUGRWKW
    MVIVIWBWBWJWLWBUHWJUIDUAZUIUBFZUJZUIGUKZUIEUAZWTUJZUIGUKZJZWLWHXBWIXEWHWSUIWGUAZUJZUIGUKXBUIDWGU
    LXHXAUIWSWSXGWTWSUHZLUIUBUMZUNUOUPWIXCXGUJZUIGUKXEUIEWGULXKXDUIXCXCXGWTXCUHXJUNUOUPUQWLXFWLUBVOM
    GZUAZUBWEMGUAZJXFVOWEMUBURXMXBXNXEXMUBWSUIVMUAZUJZUIGUKZMGZUAZXBVOXQMUBUIDVMULZUSXSUBXPMGZUAZUIG
    UKXBXPMUBUIUTYBXAUIYBUBWSMGZUAZUBXOMGZUAZUJXAWSXOMUBVAYDWSYFWTWSMUBVBYFUBUIMFZMGZUAWTXOYGMUBLUIM
    UMZUSMUBUIVCUPZUNUPUOUPUPXNUBXCXOUJZUIGUKZMGUAZXEWEYLMUBUIEVMULUSYMUBYKMGUAZUIGUKXEYKMUBUIUTYNXD
    UIYNUBXCMGUAZYFUJXDXCXOMUBVAYOXCYFWTXCMUBVBYJUNUPUOUPUPUQUPVDUPUQVIUHZVEVFVGWBWDVIVIVLVLWAWCVLUH
    WAUICUAZUIKFZUJZUIGUKZWSYRUJZUIGUKZJZWCVSYTVTUUBVSYQUIVRUAZUJZUIGUKYTUICVRULUUEYSUIYQYQUUDYRYQUH
    LUIKUMZUNUOUPVTWSUUDUJZUIGUKUUBUIDVRULUUGUUAUIWSWSUUDYRXIUUFUNUOUPUQWCUUCWCKVNMGUAZKXLUAZJUUCVNV
    OMKURUUHYTUUIUUBUUHKYQXOUJZUIGUKZMGUAZYTVNUUKMKUICVMULUSUULKUUJMGUAZUIGUKYTUUJMKUIUTUUMYSUIUUMKY
    QMGUAZKYEUAZUJYSYQXOMKVAUUNYQUUOYRYQMKVBUUOKYHUAYRXOYGMKYIUSMKUIVCUPZUNUPUOUPUPUUIKXRUAZUUBVOXQM
    KXTUSUUQKYAUAZUIGUKUUBXPMKUIUTUURUUAUIUURKYCUAZUUOUJUUAWSXOMKVAUUSWSUUOYRWSMKVBUUPUNUPUOUPUPUQUP
    VDUPUQYPVEVFVG $.
$}

$( desc-at: *14.242 with its equivalence turned round: under ph x . <->_x . x = b, ps(ix)(ph x) . <-> . ps b. $)
${
  $d m ph $.
  $d m ps $.
  $d m vb $.
  $d m x $.
  $d vb x $.
  desc-at $p |- ( ( fiff ph ( \ x . ( x = vb ) ) ) -> ( ( desc ph ps ) <-> ( ps vb ) ) ) $=
    ( wdesc wap wident tlam wfiff wa wi v.m t3_27 q13_101 ded-a t3_26 qsyl t2_08 qcomp q14_121
    ded-mp ded-desc t3_3 ax-mp desc-from ded-iffi )
    BCEZDCFZBADGAHIZUIUGJZUHKUIUGUHKKUHUJABCLUIUGMLCFZUHUJBALGAHIZUKJZJZLDGZUKUHKZUNUOUPKUNLDCNOUNUL
    UIJUOUNULUIUNUMULUJUMMZULUKPQUNUJUIUJUMPUJUIUIUIUGPUIRZQQSABLDTQUAUNUMUKUQULUKMQUAUBUIUGUHUCUDUI
    UHJZUGKUIUHUGKKUSUSUGUSUIUHUSUIUIUIUHPURQUIUHMSABCDUEQUIUHUGUCUDUF $.
$}

$( q14_15: PM *14.15, Vol. I (1910) p. 188: |- :. (ix)(ph x) = b . -> : ps{(ix)(ph x)} . <-> . ps b. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d vb x $.
  $d vb y $.
  q14_15 $p |- ( ( desc ph ( \ y . ( y = vb ) ) ) -> ( ( desc ph ps ) <-> ( ps vb ) ) ) $=
    ( wident tlam wdesc v.x wfiff wap wb only-desc ded-a t2_08 ded-iffr desc-at qsyl )
    BADEAFGZBHDEHFIZBCGDCJKSRRSRKRHABDLMRNOHBCDPQ $.
$}

$( q14_16: PM *14.16, Vol. I (1910) p. 188: |- :. (ix)(ph x) = (ix)(ps x) . -> : ch{(ix)(ph x)} . <-> . ch{(ix)(ps x)}. $)
${
  $d ch m $.
  $d ch n $.
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m v $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d ph v $.
  $d ph vb $.
  $d ps v $.
  $d ps vb $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d y z $.
  q14_16 $p |- ( ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) -> ( ( desc ph ch ) <-> ( desc ps ch ) ) ) $=
    ( wdesc wb wident tlam tlam2 wdesc2 v.m v.x v.vb wfiff wa wex t2_08 desceq-to qsyl wi wap
    v.n t3_27 t3_26 qcomp q14_121 only-ident desc-from ded-desc t3_3 ax-mp ded-iffi cv-refl v.v
    wall df-fiff bt-ident-l cv-iff cv-all0 cv-trans cv-and bt-and0 cv-red0 cv-ball00 bt-iff0
    cv-bvac0 bt-ident-r cv-sym cv-imp cv-mp ded-ex )
    CEFZDEFZGZCDAABHBIJKZLCMNHMIZOZDVQOZPNIZVPVPVTQVPRMABCDNSTVPCMLHMIZOZDWAOZPZPZVOUAVPLVTUBZPZVOUA
    VMVNWEWEVMPZVNUAWEVMVNUAUAVNWHMCEUCWEVMUDWHCMUCHMIZOZUCEUBZPZPZDWIOZWKPZVNWMWNWKWMWCLUCHZPWNWMWC
    WPWMWHWCWHWLUEZWHWEWCWEVMUEZWEWDWCVPWDUDZWBWCUDTZTTWMWBWJPWPWMWBWJWMWHWBWQWHWEWBWRWEWDWBWSWBWCUE
    TZTTWMWLWJWHWLUDZWJWKUETUFMCLUCUGTUFMDLUCUHTWMWLWKXBWJWKUDTUFMDEUCUITUJWEVMVNUKULWEVNPZVMUAWEVNV
    MUAUAVMXCMDEUCWEVNUDXCWOPZWLVMXDWJWKXDWBWPPWJXDWBWPXDXCWBXCWOUEZXCWEWBWEVNUEZXATTXDWCWNPWPXDWCWN
    XDXCWCXEXCWEWCXFWTTTXDWOWNXCWOUDZWNWKUETUFMDLUCUGTUFMCLUCUHTXDWOWKXGWNWKUDTUFMCEUCUITUJWEVNVMUKU
    LUMWEWGVOVOVPVPWDWFVPUNWDUOCUBZUOLHZGZUOIUPZUODUBZXIGZUOIUPZPZWFWBXKWCXNWBXHUOWAUBZGZUOIUPXKUOCW
    AUQXQXJUOXHXHXPXIXHUNMUOLURZUSUTVAWCXLXPGZUOIUPXNUODWAUQXSXMUOXLXLXPXIXLUNXRUSUTVAVBWFXOWFLVRNIU
    BZLVSNIUBZPXOVRVSNLVCXTXKYAXNXTLXHUOVQUBZGZUOIUPZNIUBZXKVRYDNLUOCVQUQVDYELYCNIUBZUOIUPXKYCNLUOVE
    YFXJUOYFLXHNIUBZLYBNIUBZGXJXHYBNLVFYGXHYHXIXHNLVGYHLUONHZNIUBXIYBYINLMUONURVDNLUOVHVAZUSVAUTVAVA
    YALXLYBGZUOIUPZNIUBZXNVSYLNLUODVQUQVDYMLYKNIUBZUOIUPXNYKNLUOVEYNXMUOYNLXLNIUBZYHGXMXLYBNLVFYOXLY
    HXIXLNLVGYJUSVAUTVAVAVBVAVIVAVBVOUNVJVKVL $.
$}

$( true-pred: some predicative function is true of every individual: *12.1 at x = x. $)
${
  $d f! g! $.
  $d f! n $.
  $d f! v $.
  $d g! i $.
  $d g! m $.
  $d g! n $.
  $d g! v $.
  $d g! x $.
  $d i m $.
  $d i x $.
  $d m n $.
  $d m x $.
  $d n v $.
  $d v x $.
  true-pred $p |- ( ex ( \ f! . ( all ( \ x . ( f! x ) ) ) ) ) $=
    ( v.n wident tlam wapp1 wfiff tlam-p1 wex-p1 wall ax-12.1 v.g_p v.i wi wap-p1 v.m wap wb
    t2_08 fiff-at cv-refl v.ph_p wall-p1 df-ident cv-red0 cv-ball01 bt-imp0 cv-bapp0 cv-imp
    cv-trans cv-all1 cv-sym cv-iff cv-mp qsyl q13_15 ded-a ded-iff q10_11_21 v.v df-fiff
    cv-all0 cv-red1 cv-ball10 bt-iff1 cv-bvac1 cv-bapp1 cv-cbv0 q10_11_28-p1 ax-mp )
    CCDZCEZABFZAEZGZBHZIVNJBHZIABVLKLVPVQVLALFZAEZGZMLFZMEZJZNLVPOZLVQOZNVTPWBVTPLFZNVTPWBQZNPPDZWFV
    TVTVTWHWFRZVTSVTPVLQZPVSQZRZNVTWINPVLVSTVTVTWLWIVTUAZWJWHWKWFWJPUBFZWNNZUBHUCZWHWJPCUBFZWQNZUBHU
    CZCEQZWPVKWSCPCCUBUDUEWTPWRCEQZUBHUCWPWRCPUBUFXAWOUBXAPWQCEQZXBNWOWQWQCPUGXBWNXBWNCPUBUHZXCUIUJU
    KUJUJWHWPPPUBUDULUJAPLUHUMUIUNUOWHVTPUPUQURVTVTWFWGWMWGWFMPLUHULUIUNUSVTWDWCWEVTUTVLQZUTLFZRZUTE
    JZWDVTXDUTVSQZRZUTEJXGUTVLVSVAXIXFUTXDXDXHXEXDUAAUTLUHUMVBUJWDXGWDLXDUTVNQZRZUTEJZBHOZXGVOXLBLUT
    VLVNVAVCXMLXKBHOZUTEJXGXKUTBLVDXNXFUTXNLXDBHOZLXJBHOZRXFXDXJBLVEXOXDXPXEXDBLVFXPLUTBFZBHOXEXJXQB
    LAUTBUHVCUTBLVGUJUMUJVBUJUJULUJWCVSJZWEXRWCVRWAAMAMLUHVHULWEXRWELVMBHOZAEJXRVMABLVDXSVRAABLVGVBU
    JULUJUIUNVIVJ $.
$}

$( q14_17: PM *14.17, Vol. I (1910) p. 188: |- :. (ix)(ph x) = b . <-> : ps!(ix)(ph x) . <->_ps . ps!b. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d f! h! $.
  $d g! h! $.
  $d g! m $.
  $d g! n $.
  $d g! ph $.
  $d g! ps! $.
  $d g! t $.
  $d g! vb $.
  $d g! w! $.
  $d g! x $.
  $d g! y $.
  $d g! z $.
  $d h! m $.
  $d h! n $.
  $d h! ph $.
  $d h! ps! $.
  $d h! t $.
  $d h! vb $.
  $d h! x $.
  $d h! y $.
  $d h! z $.
  $d m n $.
  $d m ph $.
  $d m ps! $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps! $.
  $d n vb $.
  $d n x $.
  $d n z $.
  $d ph ps! $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph w! $.
  $d ph x $.
  $d ps! t $.
  $d ps! u $.
  $d ps! v $.
  $d ps! w! $.
  $d t u $.
  $d t v $.
  $d t w! $.
  $d t x $.
  $d t z $.
  $d u v $.
  $d u w! $.
  $d u x $.
  $d u z $.
  $d v w! $.
  $d v x $.
  $d v z $.
  $d vb w! $.
  $d vb x $.
  $d vb y $.
  $d w! x $.
  $d w! z $.
  $d x z $.
  q14_17 $p |- ( ( desc ph ( \ y . ( y = vb ) ) ) <-> ( fiff ( \ ps! . ( desc ph ( \ z . ( ps! z ) ) ) ) ( \ ps! . ( ps! vb ) ) ) ) $=
    ( wident tlam wdesc wapp1 tlam-p1 wfiff-p1 v.w_p wb wall-p1 wi v.g_p wap-p1 wa v.x v.m
    t3_27 wfiff wap t3_26 qsyl only-desc ded-a t2_08 ded-iffr qcomp q14_121 ident-at ded-mp
    cv-refl cv-bapp0 cv-sym cv-and cv-imp cv-mp ded-desc t3_3 ax-mp desc-from ded-iffi v.t v.u
    wall wn wex df-desc df-ex v.v bt-and0 df-fiff cv-red0 bt-iff0 cv-bap0 bt-ident-l cv-trans
    cv-iff cv-cbv0 cv-ball00 cv-bvac0 bt-ident-r cv-all0 cv-neg cv-bneg0 bt-iff1 cv-red1
    cv-bneg1 cv-ball10 bt-and1 cv-bvac1 cv-bapp1 q10_11_21-p1 cv-all1 df-fiff-p1 v.h_p v.f_p
    wex-p1 true-pred ax-10.1-p1 ax-10.1 q13_16 v.n bt-imp1 df-ident ded-iff only-ident
    ded-ex-p1 qiffI )
    DAEFAGHZDBCIBGZHZCJZECICJZKZXLDBLIBGZHZELIZMZLJZNZOXLXQOXLPYBXLDBPIBGZHZEPIZMZOXLPYBQZOYEYFXLXLY
    ERZYFOXLYEYFOOYFYISDYDTXLYEUAYIDSTFSGUBZTPIZRZRZYFOYIYJTYDUCZRZRZYFOYKYFYMYMTEFZYKYFOYMYJDSEFSGU
    BZRYQYMYJYRYMYLYJYIYLUAZYJYKUDUEYRXLYMYRXLMZYMSADEUFZUGYMYIXLYIYLUDYIXLXLXLYEUDXLUHZUEUEUIUJSDTE
    UKUETEPULUEYMYLYKYSYJYKUAUEUMYMYPYFYFYIYIYLYOYIUNYJYJYKYNYJUNZYNYKBTPUOUPUQUQYFUNZURUSUTXLYEYFVA
    VBXLYFRZYEOXLYFYEOOUUEYRYFRZYEUUEYRYFYRXLUUEYTUUEUUAUGUUEXLXLXLYFUDUUBUEUIXLYFUAUJYREYDUCZRZYEOU
    UFYEOSDYDEVCUUHUUFYEYEYRYRUUGYFYRUNBEPUOUQYEUNURUSUEXLYFYEVAVBVDXLXLYGYHXLUNZYGVEDUCZVEVFFZMZVEG
    VGZVFPIZRZVHZVFGZVGZVHZYFMZYHYEUUSYFYFYEDVFVEFVFGZUBZVEYDUCZRVEGZVIZUUSVFDYDVEVJZUVESUVDUCZVHZSG
    VGZVHZUUSSUVDVKZUVIUURUVIUUJVESFZMZVEGZVGZSPIZRZVHZSGVGZUURUVHUVRSUVGUVQUVGVLDUCZVLSFZMZVLGZVGZU
    VPRZUVQUVGSUVBVEGUCZSUVCVEGUCZRUWEUVBUVCVESVMUWFUWDUWGUVPUWFSSDUCZSUVAUCZMZSGZVGZVEGUCZUWDUVBUWL
    VESSDUVAVNVOUWMSUVTVLVEFZMZVLGVGZVEGUCZUWDUWLUWPVESUWJUWOSVLVLUWKUCVLUWHSGUCZVLUWISGUCZMUWOUWHUW
    ISVLVPUWRUVTUWSUWNSVLDVQUWSVLSVEFZSGUCUWNUWIUWTSVLVFSVEVRVOSVLVEVRVSVTVSWAVOUWQSUWOVEGUCZVLGVGUW
    DUWOVESVLWBUXAUWBVLUXASUVTVEGUCZSUWNVEGUCZMUWBUVTUWNVESVPUXBUVTUXCUWAUVTVESWCVESVLWDVTVSWEVSVSVS
    ZUWGSVEPIZVEGUCUVPUVCUXEVESBVEPUOVOVESPUOVSUQVSZUWDUVOUVPUVPUVOUWDUVMUWBVEVLVLUVNUCVLUUJVEGUCZVL
    UVLVEGUCZMUWBUUJUVLVEVLVPUXGUVTUXHUWAVEVLDVQVEVLSVRVTVSWAUPZUVPUNZUQVSWFWEUURUVSUUPUVRVFSSUUQUCS
    UUOVFGUCZVHUVRUUOVFSWGUXKUVQUXKSUUMVFGUCZSUUNVFGUCZRUVQUUMUUNVFSVMUXLUVOUXMUVPUXLSUULVFGUCZVEGVG
    UVOUULVFSVEWBUXNUVMVEUXNSUUJVFGUCZSUUKVFGUCZMUVMUUJUUKVFSVPUXOUUJUXPUVLUUJVFSWCVFSVEWDVTVSWEVSZV
    FSPUOUQVSWFVSWAZUPVSWFVSVSUUDVTYHUUTYHPXSLJZQZPXTLJZQZMUUTXSXTLPWHUXTUUSUYBYFUXTPDSVLFSGZUBZVLXR
    UCZRVLGZVIZLJZQZUUSXSUYGLPSDXRVLVJZWIUYIPVFUYFUCZVHZVFGVGZVHZLJZQZUUSUYGUYNLPVFUYFVKZWIUYPPUYMLJ
    ZQZVHUUSUYMLPWJUYSUURUYSPUYLLJZQZVFGVGUURUYLVFLPWKVUAUUPVFVUAPUYKLJZQZVHUUPUYKLPWJVUCUUOVUCPUUMV
    FLIZRZLJZQZUUOUYKVUELPUYKVFUYDVLGUCZVFUYEVLGUCZRVUEUYDUYEVLVFVMVUHUUMVUIVUDVUHVFVFDUCZVFUYCUCZMZ
    VFGZVGZVLGUCZUUMUYDVUNVLVFVFDUYCVNVOVUOVFUUJVEVLFZMZVEGVGZVLGUCZUUMVUNVURVLVFVULVUQVFVEVEVUMUCVE
    VUJVFGUCZVEVUKVFGUCZMVUQVUJVUKVFVEVPVUTUUJVVAVUPVFVEDVQVVAVEVFVLFZVFGUCVUPVUKVVBVFVESVFVLVRVOVFV
    EVLVRVSVTVSWAVOVUSVFVUQVLGUCZVEGVGUUMVUQVLVFVEWBVVCUULVEVVCVFUUJVLGUCZVFVUPVLGUCZMUULUUJVUPVLVFV
    PVVDUUJVVEUUKUUJVLVFWCVLVFVEWDVTVSWEVSVSVSZVUIVFVLLIZVLGUCVUDUYEVVGVLVFBVLLUOVOVLVFLUOVSUQVSZWIV
    UGPUUMLJZQZPVUDLJZQZRUUOUUMVUDLPWLVVJUUMVVLUUNUUMLPWMVFLPWNUQVSVSWFVSWEVSWFVSVSVSELPWNZVTVSZUPVS
    URUSWOXLXLYCXQUUIYCLXOQZLXPQZMZLJNZXQYAVVQLXSVVOXTVVPXSVUEVHZVFGZVGZVHZVVOXSUVBVEXRUCZRVEGZVIZVW
    BVFDXRVEVJZVWESVWDUCZVHZSGVGZVHZVWBSVWDVKZVWIVWAVWIUVOSLIZRZVHZSGVGZVWAVWHVWNSVWGVWMVWGUWDVWLRZV
    WMVWGUWFSVWCVEGUCZRVWPUVBVWCVESVMUWFUWDVWQVWLUXDVWQSVELIZVEGUCVWLVWCVWRVESBVELUOVOVESLUOVSUQVSZU
    WDUVOVWLVWLUXIVWLUNZUQVSWFWEVWAVWOVVSVWNVFSSVVTUCSVUEVFGUCZVHVWNVUEVFSWGVXAVWMVXAUXLSVUDVFGUCZRV
    WMUUMVUDVFSVMUXLUVOVXBVWLUXQVFSLUOUQVSWFVSWAZUPVSWFVSVSVVOVWBVVOLUYDVLXMUCZRVLGZVIZCJQZVWBXNVXFC
    LSDXMVLVJWIVXGLVFVXEUCZVHZVFGVGZVHZCJQZVWBVXFVXKCLVFVXEVKWIVXLLVXJCJQZVHVWBVXJCLWJVXMVWAVXMLVXIC
    JQZVFGVGVWAVXIVFCLWKVXNVVSVFVXNLVXHCJQZVHVVSVXHCLWJVXOVUEVXOLUUMVFCIZRZCJQZVUEVXHVXQCLVXHVUHVFVX
    DVLGUCZRVXQUYDVXDVLVFVMVUHUUMVXSVXPVVFVXSVFVLCIZVLGUCVXPVXDVXTVLVFBVLCUOVOVLVFCUOVSUQVSWIVXRLUUM
    CJQZLVXPCJQZRVUEUUMVXPCLWLVYAUUMVYBVUDUUMCLWMVFCLWNUQVSVSWFVSWEVSWFVSVSVSZUPVSVVPXTECLWNZUPVTWPX
    QVVRLXOXPWQZUPVSURUSXLXQWRSWSIZSGVGWSJZVYGWTXQSWSXAUGXQSWRIZSGZVGZRZXLOXQWRVYGQZRZXLOXLVYKSDBWRI
    BGZTDVYNHZEWRIZVYKVYKYCVYOVYPMZVYKXQOVYKYCOVYKXQXQXQVYJUDXQUHUEZVYKVYKXQYCVYKUNZXQVVRYCVYEVVQYAL
    VVOXSVVPXTVVOVWBXSVYCVWBVWEXSVWBVWJVWEVWAVWIVWAVWOVWIVXCVWNVWHSVWMVWGVWMVWPVWGUVOUWDVWLVWLUWDUVO
    UWBUVMVLVEVEUWCUCVEUVTVLGUCZVEUWAVLGUCZMUVMUVTUWAVLVEVPVYTUUJWUAUVLVLVEDVQVLVESVRVTVSWAUPZVWTUQV
    WGVWPVWSUPVSWFWEVSWFVWEVWJVWKUPVSXSVWEVWFUPVSVSVYDVTWPVSZURUSYCWRYBQZOYCVYQOWRYBXBYCYCWUDVYQYCUN
    ZWUDUUMVFWRIZRZVHZVFGZVGZVHZVYPMZVYQWUDWRUXSQZWRUYAQZMWULXSXTLWRWHWUMWUKWUNVYPWUMWRUYHQZWUKXSUYG
    LWRUYJWIWUOWRUYOQZWUKUYGUYNLWRUYQWIWUPWRUYRQZVHWUKUYMLWRWJWUQWUJWUQWRUYTQZVFGVGWUJUYLVFLWRWKWURW
    UHVFWURWRVUBQZVHWUHUYKLWRWJWUSWUGWUSWRVUFQZWUGUYKVUELWRVVHWIWUTWRVVIQZWRVVKQZRWUGUUMVUDLWRWLWVAU
    UMWVBWUFUUMLWRWMVFLWRWNUQVSVSWFVSWEVSWFVSVSVSELWRWNVTVSWUKVYOVYPVYPWUKUVBVEVYNUCZRVEGZVIZVYOWUKS
    WVDUCZVHZSGVGZVHZWVEWUJWVHWUJUVOVYHRZVHZSGVGWVHWUHWVKVFSSWUIUCSWUGVFGUCZVHWVKWUGVFSWGWVLWVJWVLUX
    LSWUFVFGUCZRWVJUUMWUFVFSVMUXLUVOWVMVYHUXQVFSWRUOUQVSWFVSWAWVKWVGSWVJWVFWVJUWDVYHRZWVFUVOUWDVYHVY
    HWUBVYHUNUQWVFWVNWVFUWFSWVCVEGUCZRWVNUVBWVCVESVMUWFUWDWVOVYHUXDWVOSVEWRIZVEGUCVYHWVCWVPVESBVEWRU
    OVOVESWRUOVSUQVSUPVSWFWEVSWFWVEWVISWVDVKUPVSVYOWVEVFDVYNVEVJUPVSVYPUNVTVSURUSUEVYKVYJVYPXQVYJUAV
    YJEVYIUCZOVYJVYPOEVYIXCVYJVYJWVQVYPVYJUNSEWRUOURUSUEUIVYKYJTWRIZRZRZXLOVYKYJTVYNUCZRZRZXLOYRXLWV
    TYTWVTUUAUGWVTYJYQRYRWVTYJYQWVTWVSYJVYKWVSUAYJWVRUDUEZETFZYQWVTWWEYQMWVTETXDUGWVTXTTLIZOLJZNZOWV
    TWWEOWVTPWWGWVTYFYKOZOZWVTPWWGQZOWVTYFRZYKOWWJYKWWLSDYDXEYEYFWWLWWLYCYGWWLXQOWWLYCOWWLWVTXQWVTYF
    UDZWVTVYKXQVYKWVSUDVYRUEUEWWLWWLXQYCWWLUNZWUCURUSYCYHOYCYGOPYBXBYCYCYHYGWUEYHUUTYGVVNUUSYEYFYFUU
    SUVEYEUUSUVJUVEUURUVIUURUVSUVIUXRUVRUVHSUVQUVGUVQUWEUVGUVOUWDUVPUVPWUBUXJUQUVGUWEUXFUPVSWFWEVSWF
    UVEUVJUVKUPVSYEUVEUVFUPVSUUDVTVSURUSUEWVTYFUAUIWWLDSXEFSGUBZXEPIZRZRZYKOWWLWWOXEYDUCZRZRZYKOWWPY
    KWWRWWRXETFZWWPYKOWWRWWOYJRWXBWWRWWOYJWWRWWQWWOWWLWWQUAZWWOWWPUDUEWWRWWLYJWWLWWQUDWWLWVTYJWWMWWD
    UEUEUJSDXETUKUEXETPULUEWWRWWQWWPWXCWWOWWPUAUEUMWWRWXAYKYKWWLWWLWWQWWTWWNWWOWWOWWPWWSWWOUNWWSWWPB
    XEPUOUPUQUQYKUNURUSUTWVTYFYKVAVBWVTWVTWWIWWKWVTUNZWWKWWIWWKUYBPWWFLJQZOWWIXTWWFLPXFUYBYFWXEYKVVM
    TLPWNURVSUPURUSWOWVTWVTWWHWWEWXDWWEWWHETLXGUPURUSXHUJSDTEXIUEXHWVTWWCXLXLVYKVYKWVSWWBVYSYJYJWVRW
    WAUUCWWAWVRBTWRUOUPUQUQUUIURUSUTVYKVYMXLXLXQXQVYJVYLXQUNVYLVYJVYLWRVYFWSJQZSGVGVYJVYFSWSWRWKWXFV
    YHSSWSWRWNWEVSUPUQUUIURUSXJXK $.
$}

$( q14_171: PM *14.171, Vol. I (1910) p. 189: |- :. (ix)(ph x) = b . <-> : ps!b . ->_ps . ps!(ix)(ph x). PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d f! h! $.
  $d g! h! $.
  $d g! m $.
  $d g! n $.
  $d g! ph $.
  $d g! ps! $.
  $d g! t $.
  $d g! vb $.
  $d g! w! $.
  $d g! x $.
  $d g! y $.
  $d g! z $.
  $d h! m $.
  $d h! n $.
  $d h! ph $.
  $d h! ps! $.
  $d h! t $.
  $d h! vb $.
  $d h! x $.
  $d h! y $.
  $d h! z $.
  $d m n $.
  $d m ph $.
  $d m ps! $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n ph $.
  $d n ps! $.
  $d n vb $.
  $d n x $.
  $d n z $.
  $d ph ps! $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph w! $.
  $d ph x $.
  $d ps! t $.
  $d ps! u $.
  $d ps! v $.
  $d ps! w! $.
  $d t u $.
  $d t v $.
  $d t w! $.
  $d t x $.
  $d t z $.
  $d u v $.
  $d u w! $.
  $d u x $.
  $d u z $.
  $d v w! $.
  $d v x $.
  $d v z $.
  $d vb w! $.
  $d vb x $.
  $d vb y $.
  $d w! x $.
  $d w! z $.
  $d x z $.
  q14_171 $p |- ( ( desc ph ( \ y . ( y = vb ) ) ) <-> ( fimp ( \ ps! . ( ps! vb ) ) ( \ ps! . ( desc ph ( \ z . ( ps! z ) ) ) ) ) ) $=
    ( wident tlam wdesc wapp1 tlam-p1 wfimp-p1 v.w_p wi wall-p1 v.g_p wap-p1 wa v.x wfiff wb
    only-desc ded-a t3_26 t2_08 qsyl ded-iffr t3_27 qcomp wap desc-from cv-refl cv-bapp0 cv-and
    cv-imp cv-mp t3_3 ax-mp v.t v.u wall wn wex df-desc df-ex v.v bt-and0 df-fiff cv-red0
    bt-iff0 cv-bap0 bt-ident-l cv-trans cv-iff cv-cbv0 cv-ball00 cv-bvac0 bt-ident-r cv-all0
    cv-sym cv-neg cv-bneg0 bt-imp1 cv-bapp1 cv-red1 cv-bneg1 cv-ball10 bt-and1 cv-bvac1
    q10_11_21-p1 cv-all1 df-fimp-p1 v.h_p v.f_p wex-p1 true-pred v.m ax-10.1-p1 ax-10.1 ded-mp
    q13_16 v.n q14_121 ident-at ded-desc df-ident ded-iff only-ident ded-ex-p1 qiffI )
    DAEFAGHZECICJZDBCIBGZHZCJZKZXJELIZDBLIBGZHZMZLJZNZMXJXOMXJOXTXJEOIZDBOIBGZHZMZMZXJOXTPZMXJYBQZYD
    MYFYHDREFRGSZYBQZYDYHYIYBYIXJYHYIXJTZYHRADEUAZUBYHXJXJXJYBUCXJUDUEUFXJYBUGUHYIEYCUIZQZYDMYJYDMRD
    YCEUJYNYJYDYDYIYIYMYBYIUKBEOULUMYDUKUNUOUEXJYBYDUPUQXJXJYEYGXJUKZYEYBURDUIZURUSFZTZURGUTZUSOIZQZ
    VAZUSGZUTZVAZMZYGYBYBYDUUEYBUKZYDDUSURFUSGZSZURYCUIZQURGZVBZUUEUSDYCURVCZUULRUUKUIZVAZRGUTZVAZUU
    ERUUKVDZUUPUUDUUPYPURRFZTZURGZUTZROIZQZVAZRGUTZUUDUUOUVERUUNUVDUUNVEDUIZVERFZTZVEGZUTZUVCQZUVDUU
    NRUUIURGUIZRUUJURGUIZQUVLUUIUUJURRVFUVMUVKUVNUVCUVMRRDUIZRUUHUIZTZRGZUTZURGUIZUVKUUIUVSURRRDUUHV
    GVHUVTRUVGVEURFZTZVEGUTZURGUIZUVKUVSUWCURRUVQUWBRVEVEUVRUIVEUVORGUIZVEUVPRGUIZTUWBUVOUVPRVEVIUWE
    UVGUWFUWARVEDVJUWFVERURFZRGUIUWAUVPUWGRVEUSRURVKVHRVEURVKVLVMVLVNVHUWDRUWBURGUIZVEGUTUVKUWBURRVE
    VOUWHUVIVEUWHRUVGURGUIZRUWAURGUIZTUVIUVGUWAURRVIUWIUVGUWJUVHUVGURRVPURRVEVQVMVLVRVLVLVLZUVNRUROI
    ZURGUIUVCUUJUWLURRBUROULVHURROULVLUMVLZUVKUVBUVCUVCUVBUVKUUTUVIURVEVEUVAUIVEYPURGUIZVEUUSURGUIZT
    UVIYPUUSURVEVIUWNUVGUWOUVHURVEDVJURVERVKVMVLVNVSZUVCUKZUMVLVTVRUUDUVFUUBUVEUSRRUUCUIRUUAUSGUIZVA
    UVEUUAUSRWAUWRUVDUWRRYSUSGUIZRYTUSGUIZQUVDYSYTUSRVFUWSUVBUWTUVCUWSRYRUSGUIZURGUTUVBYRUSRURVOUXAU
    UTURUXARYPUSGUIZRYQUSGUIZTUUTYPYQUSRVIUXBYPUXCUUSYPUSRVPUSRURVQVMVLVRVLZUSROULUMVLVTVLVNZVSVLVTV
    LVLUNYGUUFYGOXPLJZPZOXRLJZPZMUUFXPXRLOWBUXGYBUXIUUEELOWCZUXIODRVEFRGZSZVEXQUIZQVEGZVBZLJZPZUUEXR
    UXOLORDXQVEVCZWDUXQOUSUXNUIZVAZUSGUTZVAZLJZPZUUEUXOUYBLOUSUXNVDZWDUYDOUYALJZPZVAUUEUYALOWEUYGUUD
    UYGOUXTLJZPZUSGUTUUDUXTUSLOWFUYIUUBUSUYIOUXSLJZPZVAUUBUXSLOWEUYKUUAUYKOYSUSLIZQZLJZPZUUAUXSUYMLO
    UXSUSUXLVEGUIZUSUXMVEGUIZQUYMUXLUXMVEUSVFUYPYSUYQUYLUYPUSUSDUIZUSUXKUIZTZUSGZUTZVEGUIZYSUXLVUBVE
    USUSDUXKVGVHVUCUSYPURVEFZTZURGUTZVEGUIZYSVUBVUFVEUSUYTVUEUSURURVUAUIURUYRUSGUIZURUYSUSGUIZTVUEUY
    RUYSUSURVIVUHYPVUIVUDUSURDVJVUIURUSVEFZUSGUIVUDUYSVUJUSURRUSVEVKVHUSURVEVKVLVMVLVNVHVUGUSVUEVEGU
    IZURGUTYSVUEVEUSURVOVUKYRURVUKUSYPVEGUIZUSVUDVEGUIZTYRYPVUDVEUSVIVULYPVUMYQYPVEUSVPVEUSURVQVMVLV
    RVLVLVLZUYQUSVELIZVEGUIUYLUXMVUOVEUSBVELULVHVEUSLULVLUMVLZWDUYOOYSLJZPZOUYLLJZPZQUUAYSUYLLOWGVUR
    YSVUTYTYSLOWHUSLOWCUMVLVLVTVLVRVLVTVLVLVLUNVLZVSVLUNUOWIXJXJYAXOYOYALXKPZLXNPZMZLJNZXOXSVVDLXPVV
    BXRVVCVVBXPECLWCZVSXRUYMVAZUSGZUTZVAZVVCXRUUIURXQUIZQURGZVBZVVJUSDXQURVCZVVMRVVLUIZVAZRGUTZVAZVV
    JRVVLVDZVVQVVIVVQUVBRLIZQZVAZRGUTZVVIVVPVWBRVVOVWAVVOUVKVVTQZVWAVVOUVMRVVKURGUIZQVWDUUIVVKURRVFU
    VMUVKVWEVVTUWKVWERURLIZURGUIVVTVVKVWFURRBURLULVHURRLULVLUMVLZUVKUVBVVTVVTUWPVVTUKZUMVLVTVRVVIVWC
    VVGVWBUSRRVVHUIRUYMUSGUIZVAVWBUYMUSRWAVWIVWAVWIUWSRUYLUSGUIZQVWAYSUYLUSRVFUWSUVBVWJVVTUXDUSRLULU
    MVLVTVLVNZVSVLVTVLVLVVCVVJVVCLUXLVEXLUIZQVEGZVBZCJPZVVJXMVWNCLRDXLVEVCWDVWOLUSVWMUIZVAZUSGUTZVAZ
    CJPZVVJVWNVWSCLUSVWMVDWDVWTLVWRCJPZVAVVJVWRCLWEVXAVVIVXALVWQCJPZUSGUTVVIVWQUSCLWFVXBVVGUSVXBLVWP
    CJPZVAVVGVWPCLWEVXCUYMVXCLYSUSCIZQZCJPZUYMVWPVXECLVWPUYPUSVWLVEGUIZQVXEUXLVWLVEUSVFUYPYSVXGVXDVU
    NVXGUSVECIZVEGUIVXDVWLVXHVEUSBVECULVHVEUSCULVLUMVLWDVXFLYSCJPZLVXDCJPZQUYMYSVXDCLWGVXIYSVXJUYLYS
    CLWHUSCLWCUMVLVLVTVLVRVLVTVLVLVLZVSVLUNWJXOVVELXKXNWKZVSVLUNUOXJXOWLRWMIZRGUTWMJZVXNWNXORWMWOUBX
    ORWLIZRGZUTZQZXJMXOWLVXNPZQZXJMXJVXRRDBWLIBGZWPEWLIZDVYAHZVXRVXRYAVYBVYCMZVXRXOMVXRYAMVXRXOXOXOV
    XQUCXOUDUEZVXRVXRXOYAVXRUKZXOVVEYAVXLVVDXSLVVBXPVVCXRVVFVVCVVJXRVXKVVJVVMXRVVJVVRVVMVVIVVQVVIVWC
    VVQVWKVWBVVPRVWAVVOVWAVWDVVOUVBUVKVVTVVTUVKUVBUVIUUTVEURURUVJUIURUVGVEGUIZURUVHVEGUIZTUUTUVGUVHV
    EURVIVYGYPVYHUUSVEURDVJVEURRVKVMVLVNVSZVWHUMVVOVWDVWGVSVLVTVRVLVTVVMVVRVVSVSVLXRVVMVVNVSVLVLUNWJ
    VLZUNUOYAWLXTPZMYAVYDMWLXTWQYAYAVYKVYDYAUKZVYKVYBYSUSWLIZQZVAZUSGZUTZVAZMZVYDVYKWLUXFPZWLUXHPZMV
    YSXPXRLWLWBVYTVYBWUAVYRELWLWCWUAWLUXPPZVYRXRUXOLWLUXRWDWUBWLUYCPZVYRUXOUYBLWLUYEWDWUCWLUYFPZVAVY
    RUYALWLWEWUDVYQWUDWLUYHPZUSGUTVYQUXTUSLWLWFWUEVYOUSWUEWLUYJPZVAVYOUXSLWLWEWUFVYNWUFWLUYNPZVYNUXS
    UYMLWLVUPWDWUGWLVUQPZWLVUSPZQVYNYSUYLLWLWGWUHYSWUIVYMYSLWLWHUSLWLWCUMVLVLVTVLVRVLVTVLVLVLUNVLVYB
    VYBVYRVYCVYBUKVYRUUIURVYAUIZQURGZVBZVYCVYRRWUKUIZVAZRGUTZVAZWULVYQWUOVYQUVBVXOQZVAZRGUTWUOVYOWUR
    USRRVYPUIRVYNUSGUIZVAWURVYNUSRWAWUSWUQWUSUWSRVYMUSGUIZQWUQYSVYMUSRVFUWSUVBWUTVXOUXDUSRWLULUMVLVT
    VLVNWURWUNRWUQWUMWUQUVKVXOQZWUMUVBUVKVXOVXOVYIVXOUKUMWUMWVAWUMUVMRWUJURGUIZQWVAUUIWUJURRVFUVMUVK
    WVBVXOUWKWVBRURWLIZURGUIVXOWUJWVCURRBURWLULVHURRWLULVLUMVLVSVLVTVRVLVTWULWUPRWUKVDVSVLVYCWULUSDV
    YAURVCVSVLUNVLUNUOUEVXRVXQVYBXOVXQUGVXQEVXPUIZMVXQVYBMEVXPWRVXQVXQWVDVYBVXQUKREWLULUNUOUEWSVXRDR
    WPFRGSZWPWLIZQZQZXJMVXRWVEWPVYAUIZQZQZXJMYIXJWVHYKWVHYLUBWVHWVEWPEFZQYIWVHWVEWVLWVHWVGWVEVXRWVGU
    GWVEWVFUCUEZEWPFZWVLWVHWVNWVLTWVHEWPWTUBWVHXPWPLIZMLJZNZMWVHWVNMWVHOWVPWVHYBWPOIZMZMZWVHOWVPPZMW
    VHYBQZWVRMWVTWVRWWBRDYCXAYBYDWWBWWBYAYEWWBXOMWWBYAMWWBWVHXOWVHYBUCZWVHVXRXOVXRWVGUCVYEUEUEWWBWWB
    XOYAWWBUKZVYJUNUOYAYGMYAYEMOXTWQYAYAYGYEVYLYGUUFYEVVAYBYBUUEYDUUGUUEUULYDUUEUUQUULUUDUUPUUDUVFUU
    PUXEUVEUUORUVDUUNUVDUVLUUNUVBUVKUVCUVCVYIUWQUMUUNUVLUWMVSVLVTVRVLVTUULUUQUURVSVLYDUULUUMVSVLUNVL
    UNUOUEWVHYBUGWSWWBDRXAFRGSZXAOIZQZQZWVRMWWBWWEXAYCUIZQZQZWVRMWWFWVRWWHWWHXAWPFZWWFWVRMWWHWWEWVEQ
    WWLWWHWWEWVEWWHWWGWWEWWBWWGUGZWWEWWFUCUEWWHWWBWVEWWBWWGUCWWBWVHWVEWWCWVMUEUEUHRDXAWPXBUEXAWPOXCU
    EWWHWWGWWFWWMWWEWWFUGUEWSWWHWWKWVRWVRWWBWWBWWGWWJWWDWWEWWEWWFWWIWWEUKWWIWWFBXAOULVSUMUMWVRUKUNUO
    XDWVHYBWVRUPUQWVHWVHWVSWWAWVHUKZWWAWVSWWAUXGOWVOLJPZMWVSXPWVOLOWBUXGYBWWOWVRUXJWPLOWCUNVLVSUNUOW
    IWVHWVHWVQWVNWWNWVNWVQEWPLXEVSUNUOXFUHRDWPEXGUEXFWVHWVKXJXJVXRVXRWVGWVJVYFWVEWVEWVFWVIWVEUKWVIWV
    FBWPWLULVSUMUMYOUNUOXDVXRVXTXJXJXOXOVXQVXSXOUKVXSVXQVXSWLVXMWMJPZRGUTVXQVXMRWMWLWFWWPVXORRWMWLWC
    VRVLVSUMYOUNUOXHXI $.
$}

$( q14_18: PM *14.18, Vol. I (1910) p. 189: |- :. E!(ix)(ph x) . -> : (x) . ps x . -> . ps(ix)(ph x). $)
${
  $d m ph $.
  $d m ps $.
  $d m x $.
  q14_18 $p |- ( ( descex ph ) -> ( ( all ps ) -> ( desc ph ps ) ) ) $=
    ( wdescex wall wa wdesc wi v.x v.m t3_26 t2_08 qsyl wident tlam wfiff wap t3_27 ax-10.1
    qcomp desc-from ded-descex t3_3 ax-mp )
    ACZBDZEZABFZGUDUEUGGGUGUFHAIUFUDUDUDUEJUDKLUFAHIMHNOZEZUHIBPZEUGUIUHUJUFUHQUIUEUJUIUFUEUFUHJUDUE
    QLIBRLSHABITLUAUDUEUGUBUC $.
$}

$( q14_202: PM *14.202, Vol. I (1910) p. 189: |- :. ph x . <->_x . x = b : <-> : (ix)(ph x) = b : <-> : ph x . <->_x . b = x : <-> : b = (ix)(ph x). The chain of equivalences means (p <-> q), (q <-> r) and (r <-> s), as in *4.02; it is written so. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d i m $.
  $d i n $.
  $d i ph $.
  $d i v $.
  $d i vb $.
  $d i x $.
  $d m n $.
  $d m ph $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d n ph $.
  $d n vb $.
  $d n x $.
  $d n y $.
  $d ph v $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d vb y $.
  q14_202 $p |- ( ( ( fiff ph ( \ x . ( x = vb ) ) ) <-> ( desc ph ( \ y . ( y = vb ) ) ) ) /\ ( ( ( desc ph ( \ y . ( y = vb ) ) ) <-> ( fiff ph ( \ x . ( vb = x ) ) ) ) /\ ( ( fiff ph ( \ x . ( vb = x ) ) ) <-> ( desc ph ( \ y . ( vb = y ) ) ) ) ) ) $=
    ( wident tlam wfiff wdesc wb wa only-desc v.i wi v.m wap q13_16 ded-a t3_26 t2_08 ded-iffr
    qsyl fiff-at cv-refl bt-ident-l cv-iff cv-imp cv-mp t3_27 ded-iff t3_3 ax-mp ded-iffi
    bt-ident-r cv-sym ded-fiff v.v wall df-fiff cv-trans cv-all0 qiffI q13_15 qcomp desc-from
    bt-iff0 cv-bap0 cv-red0 cv-cbv0 cv-and v.n only-ident ded-desc qandI )
    CADEAFZGZCBDEBFHZIZVPCDAEAFZGZIZVSCDBEBFZHZIZJABCDKZVTWCVPVSVPCDLELFZGZMVPVSMVPNCWEVPNCOZDNEZIZM
    VPWGNWEOZIZMWGWHVPVPWGJZWHMVPWGWHMZMNDEZWHWLWNWHIZWLNDPZQWGWNWLWLVOWGWNIZWLVPVOVPWGRVOVPVPVQVPWD
    QVPSTZUAVOWGNVNOZIZMVOWQMNCVNUBVOVOWTWQVOUCWGWGWSWNWGUCZANDUDUEUFUGZUAVPWGUHUIUIVPWGWHUJUKVPWHJZ
    WGMVPWHWGMZMWGWNXCXCVOWQXCVPVOVPWHRWRUAXBUAWHWNXCWHWNIZXCDNPZQVPWHUHUITVPWHWGUJUKULVPVPWIWKVPUCZ
    WGWGWHWJXAWJWHLNDUMUNUEZUFUGUOVPVPWFVSXGWFUPCOZUPWEOZIZUPFUQZVSUPCWEURXLXIUPVROZIZUPFUQZVSXKXNUP
    XIXIXJXMXIUCZXJDUPEZXMLUPDUMXMXQAUPDUMUNUSUEUTVSXOUPCVRURUNUSUSZUFUGVOVPVSVQVSWDQVSCLDEZLFZGZMVS
    VOMVSNCXTVSWQMVSWGNXTOZIZMWGWNVSVSWGJZWNMVSWGWNMMWHWNYDXEYDXFQWGWHYDYDVSWIYDVSVSVSWGRVSSZUAVSWGN
    VROZIZMVSWIMNCVRUBVSVSYGWIVSUCZWGWGYFWHXAANDUMUEUFUGZUAVSWGUHUIUIVSWGWNUJUKVSWNJZWGMVSWNWGMMWGWH
    YJYJVSWIYJVSVSVSWNRYEUAYIUAWNWHYJWOYJWPQVSWNUHUITVSWNWGUJUKULVSVSWQYCYHWGWGWNYBXAYBWNLNDUDUNUEUF
    UGUOZVSVSYAVOYHYAXIUPXTOZIZUPFUQZVOUPCXTURZYNXIUPVNOZIZUPFUQZVOYMYQUPXIXIYLYPXPYLUPDEZYPLUPDUDZY
    PYSAUPDUDUNUSUEUTVOYRUPCVNURUNUSUSUFUGUIVAVSWBVSYADDEZJZWBVSYAUUAYKUUAVSDVBQVCVODWAOZJZWBMUUBWBM
    ACWADVDUUDUUBWBWBVOYAUUCUUAVOLCOZLVNOZIZLFZUQZYALCVNURUUIYNYAUUIXIYSIZUPFUQYNUUGUUJLUPUPUUHOUPUU
    ELFOZUPUUFLFOZIUUJUUEUUFLUPVEUUKXIUULYSLUPCVFUULYLYSUUFXSLUPALDUDVGYTUSUEUSVHUUJYMUPXIXIYSYLXPYL
    YSYTUNUEUTUSYAYNYOUNUSUSBDDUMVIWBUCZUFUGUAWBWFMWBVSMWFWBACWAVJWBSWBCAVJEAFGZDVJEZJZJZWFMWBUUNVJW
    AOZJZJZWFMUUQNCWEUUQWIMUUQWKMWGWHUUQUUQWGJZWHMUUQWMMWNWHUVAWOUVAWPQWGWNUVAUVAVOWQUVAUUQVOUUQWGRU
    UQUUNVJDEZJVOUUQUUNUVBUUQUUPUUNWBUUPUHZUUNUUORUAUUOUVBUUQUUOUVBIUUQDVJPQUUQUUPUUOUVCUUNUUOUHUAUI
    VCACVJDVKUAZUAXBUAUUQWGUHUIUIUUQWGWHUJUKUUQWHJZWGMUUQXDMWGWNUVEUVEVOWQUVEUUQVOUUQWHRUVDUAXBUAWHW
    NUVEXEUVEXFQUUQWHUHUITUUQWHWGUJUKULUUQUUQWIWKUUQUCXHUFUGUOUUQUUTWFWFWBWBUUPUUSUUMUUNUUNUUOUURUUN
    UCUURUUOBVJDUMUNVIVIWFUCUFUGVLWBWBWFVSUUMXRUFUGVAVMVM $.
$}

$( q14_203: PM *14.203, Vol. I (1910) p. 189: |- :. E!(ix)(ph x) . <-> : (Ex) . ph x : ph x . ph y . ->_{x,y} . x = y. $)
${
  $d i m $.
  $d i n $.
  $d i ph $.
  $d i v $.
  $d i x $.
  $d m n $.
  $d m ph $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d n ph $.
  $d n x $.
  $d n y $.
  $d ph v $.
  $d ph x $.
  $d ph y $.
  $d v x $.
  $d x y $.
  q14_203 $p |- ( ( descex ph ) <-> ( ( ex ph ) /\ ( fimp2 ( \ x . ( \ y . ( ( ph x ) /\ ( ph y ) ) ) ) ( \ x . ( \ y . ( x = y ) ) ) ) ) ) $=
    ( wdescex wex wap wa tlam tlam2 wident wfimp2 v.m t2_08 wfiff t3_27 only-sat qsyl q9_1
    ded-descex q14_12 qcomp t3_26 v.i v.n wb wi tap2 fimp2-at cv-refl cv-bl2 bt-and0 cv-bap0
    cv-bvac0 cv-and cv-trans cv-red0 bt-ident-l bt-ident-r cv-imp cv-mp ded-mp t3_3 ax-mp
    q13_101 ded-a q13_16 ded-iff ded-iffi cv-sym cv-iff ded-fiff descex-from wall df-fiff v.v
    bt-iff0 cv-cbv0 cv-all0 ded-ex qiffI )
    CDZCEZAACFZBCFZGZBHIZAABJZBHIZKZGZWAWBWIWBWAACLWAMZWACALJAHZNZGZLCFZWBWNWMWOWAWMOACLPQLCRQSWAWAW
    IWKABCTQUAWAWJLCWJWJWBWJMZWBWIUBQWJWOGZCUCLJZUCHZNZWAWQUDCWSWQUDCFZUDLJZUEZUFWQXAUDWSFZUEZUFXAXB
    WQWQXAGZXBUFWQXAXBUFUFXAWOGZXBXFXFWIXGXBUFZXFWJWIXFWQWJWQXAUBZWQWJWJWJWOUBWPQQWBWIOQWILUDWFUGFZL
    UDWHUGFZUFZUFWIXHUFUDLWFWHUHWIWIXLXHWIUIXJXGXKXBXJLUDWEAHFZBHFZXGWEABUDLUJXNLXAWDGZBHFZXGXMXOBLX
    MUDWCAHFZUDWDAHFZGXOWCWDAUDUKXQXAXRWDAUDCULWDAUDUMUNUOUPXPLXABHFZLWDBHFZGXGXAWDBLUKXSXAXTWOXABLU
    MBLCULUNUOUOUOXKLUDWGAHFZBHFZXBWGABUDLUJYBLUDBJZBHFXBYAYCBLAUDBUQUPBLUDURUOUOUSUSUTQXFXAWOWQXAOX
    FWQWOXIWJWOOZQUAVAWQXAXBVBVCWQXBGZXAUFWQXBXAUFUFWOXAYELUDJZWOXAUFZYEYFYGUFYELUDCVDVEXBYFYEXBYFUE
    YEUDLVFVEWQXBOVGVAYEWQWOWQXBUBYDQVAWQXBXAVBVCVHWQWQXCXEWQUIXAXAXBXDXAUIXDXBUCUDLUQVIVJUSUTVKWMWA
    UFWTWAUFACLVLWMWTWAWAWMUCCFZUCWLFZUEZUCHZVMZWTUCCWLVNYLVOCFZVOWSFZUEZVOHVMZWTYLYMVOLJZUEZVOHVMYP
    YJYRUCVOVOYKFVOYHUCHFZVOYIUCHFZUEYRYHYIUCVOVPYSYMYTYQUCVOCULYTYNYQYIWRUCVOAUCLUQUPUCVOLUQZUOVJUO
    VQYRYOVOYMYMYQYNYMUIYNYQUUAVIVJVRUOWTYPVOCWSVNVIUOUOWAUIUSUTQVSVT $.
$}

$( q14_204: PM *14.204, Vol. I (1910) p. 190: |- :. E!(ix)(ph x) . <-> : (Eb) . (ix)(ph x) = b. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d m ph $.
  $d m t $.
  $d m u $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph x $.
  $d t u $.
  $d t v $.
  $d t vb $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u vb $.
  $d u x $.
  $d u y $.
  $d v vb $.
  $d v x $.
  $d v y $.
  $d vb y $.
  $d x y $.
  q14_204 $p |- ( ( descex ph ) <-> ( ex ( \ vb . ( desc ph ( \ y . ( y = vb ) ) ) ) ) ) $=
    ( wdescex wident tlam wdesc wex v.x v.m t2_08 wfiff wa wb only-desc ded-a t3_27 ded-iff wap
    wi q9_1 v.t v.u wall wn v.v df-desc cv-red0 df-ex cv-bneg0 cv-ball00 bt-and0 df-fiff
    bt-iff0 cv-bap0 bt-ident-l cv-trans cv-iff cv-cbv0 cv-bvac0 bt-ident-r cv-all0 cv-and
    cv-neg cv-sym cv-refl cv-imp cv-mp qsyl ded-descex ded-iffr descex-from ded-ex qiffI )
    BDZBACEAFZGZCFZHZVSVOIBJVOKVOBIJEZIFLZMZBAJEAFZGZVSWAWDWBWAWDNZWBIABJOZPVOWAQRJVRSZVSTWDVSTJVRUA
    WGWDVSVSWGUBBSZUBUCEZNZUBFUDZUCJEZMZUEZUCFZUDZUEZWDWGJBIUFEIFZLZUFVPSZMUFFZHZCFSZWQVQXBCJIBVPUFU
    GUHXCJUCXASZUEZUCFUDZUEZCFSZWQXBXGCJUCXAUIUHXHJXFCFSZUEWQXFCJUJXIWPXIJXECFSZUCFUDWPXECJUCUKXJWNU
    CXJJXDCFSZUEWNXDCJUJXKWMXKJWKUCCEZMZCFSZWMXDXMCJXDUCWSUFFSZUCWTUFFSZMXMWSWTUFUCULXOWKXPXLXOUCUCB
    SZUCWRSZNZUCFZUDZUFFSZWKWSYAUFUCUCBWRUMUHYBUCWHUBUFEZNZUBFUDZUFFSZWKYAYEUFUCXSYDUCUBUBXTSUBXQUCF
    SZUBXRUCFSZNYDXQXRUCUBUNYGWHYHYCUCUBBUOYHUBUCUFEZUCFSYCXRYIUCUBIUCUFUPUHUCUBUFUPUQURUQUSUHYFUCYD
    UFFSZUBFUDWKYDUFUCUBUKYJWJUBYJUCWHUFFSZUCYCUFFSZNWJWHYCUFUCUNYKWHYLWIWHUFUCUTUFUCUBVAURUQVBUQUQU
    QXPUCUFCEZUFFSXLWTYMUFUCAUFCUPUHUFUCCUPUQVCUQUHXNJWKCFSZJXLCFSZMWMWKXLCJULYNWKYOWLWKCJUTCJUCVAVC
    UQUQVDUQVBUQVDUQUQUQZWQBUCUBEUCFZLZUBWCSZMUBFZHZWDWQIYTSZUEZIFUDZUEZUUAWPUUDWPWHUBIEZNZUBFZUDZVT
    MZUEZIFUDZUUDWNUUKUCIIWOSIWMUCFSZUEUUKWMUCIUJUUMUUJUUMIWKUCFSZIWLUCFSZMUUJWKWLUCIULUUNUUIUUOVTUU
    NIWJUCFSZUBFUDUUIWJUCIUBUKUUPUUGUBUUPIWHUCFSZIWIUCFSZNUUGWHWIUCIUNUUQWHUURUUFWHUCIUTUCIUBVAURUQV
    BUQUCIJUPVCUQVDUQUSZUUKUUCIUUJUUBUUJUFBSZUFIEZNZUFFZUDZVTMZUUBUUIUVDVTVTUVDUUIUVBUUGUFUBUBUVCSUB
    UUTUFFSZUBUVAUFFSZNUUGUUTUVAUFUBUNUVFWHUVGUUFUFUBBUOUFUBIUPURUQUSVEVTVFZVCUUBUVEUUBIYRUBFSZIYSUB
    FSZMUVEYRYSUBIULUVIUVDUVJVTUVIIIBSZIYQSZNZIFZUDZUBFSZUVDYRUVOUBIIBYQUMUHUVPIUUTUFUBEZNZUFFUDZUBF
    SZUVDUVOUVSUBIUVMUVRIUFUFUVNSUFUVKIFSZUFUVLIFSZNUVRUVKUVLIUFUNUWAUUTUWBUVQIUFBUOUWBUFIUBEZIFSUVQ
    UVLUWCIUFUCIUBUPUHIUFUBUPUQURUQUSUHUVTIUVRUBFSZUFFUDUVDUVRUBIUFUKUWDUVBUFUWDIUUTUBFSZIUVQUBFSZNU
    VBUUTUVQUBIUNUWEUUTUWFUVAUUTUBIUTUBIUFVAURUQVBUQUQUQUVJIUBJEZUBFSVTYSUWGUBIAUBJUPUHUBIJUPUQVCUQZ
    VEUQVDVBUQVDUUAUUEIYTUIZVEUQWDUUAUCBWCUBUGZVEUQUQVSVFZVGVHVIVJVOVSJVRVSKVSWDMZVOTVSWGMZVOTUWLWAV
    OWAWDUWLWEUWLWFPVSWDQVKIBJVLVIUWLUWMVOVOVSVSWDWGUWKWDWQWGWDUUAWQUWJUUAUUEWQUWIUUDWPUUDUULWPUUCUU
    KIUUBUUJUUBUVEUUJUWHUVDUUIVTVTUUIUVDUUGUVBUBUFUFUUHSUFWHUBFSZUFUUFUBFSZNUVBWHUUFUBUFUNUWNUUTUWOU
    VAUBUFBUOUBUFIUPURUQUSVEUVHVCUQVDVBWPUULUUSVEUQVDUQUQWGWQYPVEUQVCVOVFVGVHVMVN $.
$}

$( q14_205: PM *14.205, Vol. I (1910) p. 190: |- : ps(ix)(ph x) . <-> . (Eb) . b = (ix)(ph x) . ps b. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m t $.
  $d m u $.
  $d m vb $.
  $d m x $.
  $d m y $.
  $d n ph $.
  $d n ps $.
  $d n vb $.
  $d n x $.
  $d n y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph x $.
  $d ps vb $.
  $d t u $.
  $d t v $.
  $d t vb $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u vb $.
  $d u x $.
  $d u y $.
  $d v vb $.
  $d v x $.
  $d v y $.
  $d vb y $.
  $d x y $.
  q14_205 $p |- ( ( desc ph ps ) <-> ( ex ( \ vb . ( ( desc ph ( \ y . ( vb = y ) ) ) /\ ( ps vb ) ) ) ) ) $=
    ( wdesc wident tlam wap wa wex v.x v.m t2_08 wfiff t3_27 t3_26 qsyl q13_15 ded-a qcomp wi
    desc-from cv-refl bt-ident-r cv-and cv-imp cv-mp q9_1 v.t v.u wb wall wn bt-and0 v.v
    df-desc cv-red0 df-ex cv-bneg0 cv-ball00 df-fiff bt-iff0 cv-bap0 bt-ident-l cv-trans cv-iff
    cv-cbv0 cv-bvac0 cv-all0 cv-neg cv-sym ded-desc v.n q13_16 ded-iff only-ident ded-ex qiffI
    )
    BCEZBDAFAGZEZDCHZIDGZJZWDVSKBCLVSMVSBKLFKGNZLCHZIZIZBLAFAGZEZWFIZWDWHWJWFWHWELLFZIZWJWHWEWLWHWGW
    EVSWGOZWEWFPQWLWHLRSTWELWIHZIZWJUAWMWJUAKBWILUBWPWMWJWJWEWEWOWLWEUCALLUDUEWJUCUFUGQWHWGWFWNWEWFO
    QTLWCHZWDUAWKWDUALWCUHWQWKWDWDWQUIBHZUIUJFZUKZUIGULZLUJFZIZUMZUJGZULZUMZWFIZWKWQLWADGHZLWBDGHZIX
    HWAWBDLUNXIXGXJWFXILBKUOFKGZNZUOVTHZIUOGZJZDGHZXGWAXODLKBVTUOUPUQXPLUJXNHZUMZUJGULZUMZDGHZXGXOXT
    DLUJXNURUQYALXSDGHZUMXGXSDLUSYBXFYBLXRDGHZUJGULXFXRDLUJUTYCXDUJYCLXQDGHZUMXDXQDLUSYDXCYDLXADUJFZ
    IZDGHZXCXQYFDLXQUJXLUOGHZUJXMUOGHZIYFXLXMUOUJUNYHXAYIYEYHUJUJBHZUJXKHZUKZUJGZULZUOGHZXAXLYNUOUJU
    JBXKVAUQYOUJWRUIUOFZUKZUIGULZUOGHZXAYNYRUOUJYLYQUJUIUIYMHUIYJUJGHZUIYKUJGHZUKYQYJYKUJUIVBYTWRUUA
    YPUJUIBVCUUAUIUJUOFZUJGHYPYKUUBUJUIKUJUOVDUQUJUIUOVDVEVFVEVGUQYSUJYQUOGHZUIGULXAYQUOUJUIUTUUCWTU
    IUUCUJWRUOGHZUJYPUOGHZUKWTWRYPUOUJVBUUDWRUUEWSWRUOUJVHUOUJUIUDVFVEVIVEVEVEYIUJDUOFZUOGHYEXMUUFUO
    UJAUODUDUQUOUJDUDVEUEVEUQYGLXADGHZLYEDGHZIXCXAYEDLUNUUGXAUUHXBXADLVHDLUJVDUEVEVEVJVEVIVEVJVEVEVE
    DLCVCUEVEZXGWJWFWFXGBUJUIFUJGZNZUIWIHZIUIGZJZWJXGKUUMHZUMZKGULZUMZUUNXFUUQXFWRUIKFZUKZUIGZULZLKF
    ZIZUMZKGULZUUQXDUVEUJKKXEHKXCUJGHZUMUVEXCUJKUSUVGUVDUVGKXAUJGHZKXBUJGHZIUVDXAXBUJKUNUVHUVBUVIUVC
    UVHKWTUJGHZUIGULUVBWTUJKUIUTUVJUUTUIUVJKWRUJGHZKWSUJGHZUKUUTWRWSUJKVBUVKWRUVLUUSWRUJKVHUJKUIUDVF
    VEVIVEUJKLUDUEVEVJVEVGZUVEUUPKUVDUUOUVDUOBHZUOKFZUKZUOGZULZUVCIZUUOUVBUVRUVCUVCUVRUVBUVPUUTUOUIU
    IUVQHUIUVNUOGHZUIUVOUOGHZUKUUTUVNUVOUOUIVBUVTWRUWAUUSUOUIBVCUOUIKVDVFVEVGVKUVCUCZUEUUOUVSUUOKUUK
    UIGHZKUULUIGHZIUVSUUKUULUIKUNUWCUVRUWDUVCUWCKKBHZKUUJHZUKZKGZULZUIGHZUVRUUKUWIUIKKBUUJVAUQUWJKUV
    NUOUIFZUKZUOGULZUIGHZUVRUWIUWMUIKUWGUWLKUOUOUWHHUOUWEKGHZUOUWFKGHZUKUWLUWEUWFKUOVBUWOUVNUWPUWKKU
    OBVCUWPUOKUIFZKGHUWKUWFUWQKUOUJKUIVDUQKUOUIVDVEVFVEVGUQUWNKUWLUIGHZUOGULUVRUWLUIKUOUTUWRUVPUOUWR
    KUVNUIGHZKUWKUIGHZUKUVPUVNUWKUIKVBUWSUVNUWTUVOUVNUIKVHUIKUOUDVFVEVIVEVEVEUWDKLUIFZUIGHUVCUULUXAU
    IKAUILUDUQUIKLUDVEUEVEZVKVEVJVIVEVJUUNUURKUUMURZVKVEWJUUNUJBWIUIUPZVKVEWFUCZUEVEWDUCZUFUGQVLVSWD
    LWCWDMWDWKIZVSUAWDWQIZVSUAVSUXGKBWIVMUXGWKWJWDWKOZWJWFPQUXGBKVMFKGNZLVMFZIZIZVSUAUXGUXJVMWIHZIZI
    ZVSUAUXMWGVSUXMWEWFUXMUXJVMLFZIWEUXMUXJUXQUXMUXLUXJUXGUXLOZUXJUXKPQUXKUXQUXMUXKUXQUKUXMLVMVNSUXM
    UXLUXKUXRUXJUXKOQVOTKBVMLVPQUXMWKWFUXMUXGWKUXGUXLPUXIQWJWFOQTKBCLUBQUXMUXPVSVSUXGUXGUXLUXOUXGUCU
    XJUXJUXKUXNUXJUCUXNUXKAVMLUDVKUEUEVSUCZUFUGVLUXGUXHVSVSWDWDWKWQUXFWKXHWQWJXGWFWFWJUUNXGUXDUUNUUR
    XGUXCUUQXFUUQUVFXFUUPUVEKUUOUVDUUOUVSUVDUXBUVRUVBUVCUVCUVBUVRUUTUVPUIUOUOUVAHUOWRUIGHZUOUUSUIGHZ
    UKUVPWRUUSUIUOVBUXTUVNUYAUVOUIUOBVCUIUOKVDVFVEVGVKUWBUEVEVJVIXFUVFUVMVKVEVJVEVEUXEUEWQXHUUIVKVEU
    EUXSUFUGVQVR $.
$}

$( q14_22: PM *14.22, Vol. I (1910) p. 190: |- : E!(ix)(ph x) . <-> . ph(ix)(ph x). $)
${
  $d m ph $.
  $d m x $.
  q14_22 $p |- ( ( descex ph ) <-> ( desc ph ph ) ) $=
    ( wdescex wdesc v.x v.m t2_08 wident tlam wfiff wa wap t3_27 only-sat qsyl qcomp desc-from
    ded-descex t3_26 descex-from ded-desc qiffI )
    ABZAACZUCUBDAEUBFUBADEGDHIZJZUDEAKZJZUCUEUDUFUBUDLZUEUDUFUHDAEMNODAAEPNQUBUCDAAEUCFUCUGJZUDUBUIU
    GUDUCUGLUDUFRNDAESNTUA $.
$}

$( q14_241: PM *14.241, Vol. I (1910) p. 191: |- :. E!(ix)(ph x) . -> : ph y . <->_y . y = (ix)(ph x). $)
${
  $d i m $.
  $d i n $.
  $d i ph $.
  $d i u $.
  $d i v $.
  $d i vb $.
  $d i x $.
  $d i y $.
  $d m n $.
  $d m o $.
  $d m ph $.
  $d m x $.
  $d m y $.
  $d n o $.
  $d n ph $.
  $d n u $.
  $d n v $.
  $d n x $.
  $d n y $.
  $d o ph $.
  $d o x $.
  $d o y $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph x $.
  $d ph y $.
  $d t u $.
  $d t v $.
  $d t x $.
  $d u v $.
  $d u vb $.
  $d u x $.
  $d u y $.
  $d v vb $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d vb x $.
  $d vb y $.
  $d vb z $.
  $d x y $.
  $d x z $.
  $d y z $.
  q14_241 $p |- ( ( descex ph ) -> ( fiff ph ( \ y . ( desc ph ( \ z . ( y = z ) ) ) ) ) ) $=
    ( wdescex v.i wident tlam wdesc wfiff wi v.x v.m t2_08 wa v.n wap wb t3_26 t3_27 qsyl
    fiff-at cv-refl bt-ident-l cv-iff cv-imp cv-mp ded-iff qcomp desc-from bt-ident-r cv-and
    t3_3 ax-mp v.o ded-iffr cv-sym ded-desc ded-iffi v.u v.v wall wn wex df-desc df-ex v.t
    bt-and0 df-fiff cv-red0 bt-iff0 cv-bap0 cv-trans cv-cbv0 cv-ball00 cv-bvac0 cv-all0 cv-neg
    cv-bneg0 v.vb ded-fiff ded-descex )
    CDZCCEAFAGZHZEGZIZJWBCCABFBGZHZAGZIZJWFWBKCLWBMWBCKLFKGZIZNZOCWEWMOCPZCOAFAGZHZQZJWMWNOWEPZQZJWN
    WPWMWMWNNZWPJWMWNWPJJWTWLOLFZNZWPWTWLXAWTWMWLWMWNRWBWLSTZWNXAWTWTWLWNXAQZXCWLWNOWKPZQZJWLXDJOCWK
    UAWLWLXFXDWLUBZWNWNXEXAWNUBZKOLUCUDUEUFTWMWNSUGUHWLLWOPZNZWPJXBWPJKCWOLUIXJXBWPWPWLWLXIXAXGALOUJ
    UKWPUBUEUFTWMWNWPULUMWMWPNZWNJWMWPWNJJWNXKKCWOUNWMWPSXKCKUNFKGZIZOUNFZNZNZWNJXKXMUNWOPZNZNZWNJWN
    XNXPXPXMWNXNQZXPXOXMXKXOSZXMXNRTXMWNOXLPZQZJXMXTJOCXLUAXMXMYCXTXMUBZWNWNYBXNXHKOUNUCUDUEUFTXPXOX
    NYAXMXNSTUOXPXSWNWNXKXKXOXRXKUBXMXMXNXQYDXQXNAUNOUJUPUKUKXHUEUFUQWMWPWNULUMURWMWMWQWSWMUBWNWNWPW
    RXHWPUSCPZUSUTFZQZUSGVAZOUTFZNZVBZUTGZVAZVBZWRWPCUTUSFUTGZIZUSWOPZNUSGZVCZYNUTCWOUSVDYSKYRPZVBZK
    GVAZVBYNKYRVEUUBYMUUBYEUSKFZQZUSGZVAZOKFZNZVBZKGVAZYMUUAUUIKYTUUHYTVFCPZVFKFZQZVFGVAZUUGNZUUHYTK
    YPUSGPZKYQUSGPZNUUOYPYQUSKVGUUPUUNUUQUUGUUPKKCPZKYOPZQZKGZVAZUSGPZUUNYPUVBUSKKCYOVHVIUVCKUUKVFUS
    FZQZVFGVAZUSGPZUUNUVBUVFUSKUUTUVEKVFVFUVAPVFUURKGPZVFUUSKGPZQUVEUURUUSKVFVJUVHUUKUVIUVDKVFCVKUVI
    VFKUSFZKGPUVDUUSUVJKVFUTKUSUCVIKVFUSUCVLUDVLVMVIUVGKUVEUSGPZVFGVAUUNUVEUSKVFVNUVKUUMVFUVKKUUKUSG
    PZKUVDUSGPZQUUMUUKUVDUSKVJUVLUUKUVMUULUUKUSKVOUSKVFUJUDVLVPVLVLVLUUQKOUSFZUSGPUUGYQUVNUSKAUSOUJV
    IUSKOUJVLUKVLUUNUUFUUGUUGUUFUUNUUDUUMUSVFVFUUEPVFYEUSGPZVFUUCUSGPZQUUMYEUUCUSVFVJUVOUUKUVPUULUSV
    FCVKUSVFKUCUDVLVMUPUUGUBUKVLVQVPYMUUJYKUUIUTKKYLPKYJUTGPZVBUUIYJUTKVRUVQUUHUVQKYHUTGPZKYIUTGPZNU
    UHYHYIUTKVGUVRUUFUVSUUGUVRKYGUTGPZUSGVAUUFYGUTKUSVNUVTUUDUSUVTKYEUTGPZKYFUTGPZQUUDYEYFUTKVJUWAYE
    UWBUUCYEUTKVOUTKUSUJUDVLVPVLUTKOUJUKVLVQVLVMUPVLVQVLVLWRYNWROCKVSFKGZIZVSWCPZNVSGZVCZEGZPZYNWDUW
    GEOKCWCVSVDZVIUWIOUTUWFPZVBZUTGVAZVBZEGZPZYNUWGUWNEOUTUWFVEZVIUWPOUWMEGZPZVBYNUWMEOVRUWSYMUWSOUW
    LEGZPZUTGVAYMUWLEOUTVNUXAYKUTUXAOUWKEGZPZVBYKUWKEOVRUXCYJUXCOYHEUTFZNZEGZPZYJUWKUXEEOUWKUTUWDVSG
    PZUTUWEVSGPZNUXEUWDUWEVSUTVGUXHYHUXIUXDUXHUTUTCPZUTUWCPZQZUTGZVAZVSGPZYHUWDUXNVSUTUTCUWCVHVIUXOU
    TYEUSVSFZQZUSGVAZVSGPZYHUXNUXRVSUTUXLUXQUTUSUSUXMPUSUXJUTGPZUSUXKUTGPZQUXQUXJUXKUTUSVJUXTYEUYAUX
    PUTUSCVKUYAUSUTVSFZUTGPUXPUXKUYBUTUSKUTVSUCVIUTUSVSUCVLUDVLVMVIUXSUTUXQVSGPZUSGVAYHUXQVSUTUSVNUY
    CYGUSUYCUTYEVSGPZUTUXPVSGPZQYGYEUXPVSUTVJUYDYEUYEYFYEVSUTVOVSUTUSUJUDVLVPVLVLVLZUXIUTEVSFZVSGPUX
    DUWEUYGVSUTAVSEUJVIVSUTEUJVLUKVLZVIUXGOYHEGZPZOUXDEGZPZNYJYHUXDEOVGUYJYHUYLYIYHEOVOEOUTUCUKVLVLV
    QVLVPVLVQVLVLVLUPVLUDUEUFVTWAWBWBWFWJWBUBWFUURKWEPZQZKGVAZWJKCWEVHUYOUURKWIPZQZKGVAZWJUYNUYQKUUR
    UURUYMUYPUURUBUYMYHKUTFZNZVBZUTGVAZVBZUYPUYMKUWHPZVUCWDUWGEKUWJVIVUDKUWOPZVUCUWGUWNEKUWQVIVUEKUW
    RPZVBVUCUWMEKVRVUFVUBVUFKUWTPZUTGVAVUBUWLEKUTVNVUGVUAUTVUGKUXBPZVBVUAUWKEKVRVUHUYTVUHKUXFPZUYTUW
    KUXEEKUYHVIVUIKUYIPZKUYKPZNUYTYHUXDEKVGVUJYHVUKUYSYHEKVOEKUTUCUKVLVLVQVLVPVLVQVLVLVLUYPVUCUYPKUW
    DVSWGPZNVSGZVCZAGPZVUCWHVUNAKKCWGVSVDVIVUOKUTVUMPZVBZUTGVAZVBZAGPZVUCVUNVUSAKUTVUMVEVIVUTKVURAGP
    ZVBVUCVURAKVRVVAVUBVVAKVUQAGPZUTGVAVUBVUQAKUTVNVVBVUAUTVVBKVUPAGPZVBVUAVUPAKVRVVCUYTVVCKYHAUTFZN
    ZAGPZUYTVUPVVEAKVUPUXHUTVULVSGPZNVVEUWDVULVSUTVGUXHYHVVGVVDUYFVVGUTAVSFZVSGPVVDVULVVHVSUTBVSAUJV
    IVSUTAUJVLUKVLVIVVFKYHAGPZKVVDAGPZNUYTYHVVDAKVGVVIYHVVJUYSYHAKVOAKUTUCUKVLVLVQVLVPVLVQVLVLVLUPVL
    UDVPWJUYRKCWIVHUPVLVLUEUF $.
$}

$( q14_26: PM *14.26, Vol. I (1910) p. 192: |- :. E!(ix)(ph x) . -> : (Ex) . ph x . ps x . <-> . ps{(ix)(ph x)} . <-> . ph x ->_x ps x. The chain of equivalences means (p <-> q) and (q <-> r), as in *4.02; it is written so. $)
${
  $d i n $.
  $d i ph $.
  $d i ps $.
  $d m n $.
  $d m ph $.
  $d m ps $.
  $d m x $.
  $d n ph $.
  $d n ps $.
  $d n x $.
  $d ph x $.
  $d ps x $.
  q14_26 $p |- ( ( descex ph ) -> ( ( ( ex ( \ x . ( ( ph x ) /\ ( ps x ) ) ) ) <-> ( desc ph ps ) ) /\ ( ( desc ph ps ) <-> ( fimp ph ps ) ) ) ) $=
    ( wap wa tlam wex wdesc wb wfimp wdescex v.m t2_08 wident wfiff wi v.n t3_27 t3_26 desc-at
    qsyl q13_101 ded-a fiff-at cv-refl bt-ident-l cv-iff cv-imp cv-mp ded-iff ded-mp ded-iffr
    bt-and0 cv-bap0 cv-and cv-trans cv-sym ded-ex t3_3 ax-mp only-sat qcomp q9_1 ded-iffi v.i
    wall q13_16 bt-imp0 q10_11_21 df-fimp ax-10.1 desc-from ded-descex )
    ABDZACDZEAFZGZBCHZIZVRBCJZIZEBKZABLWBMWBBALNAFZOZEZVSWAVQVRWEWEVQEZVRPWEVQVRPPVRWFQVPWEVQRWFQBDZ
    QCDZEZEZVRPWFQVPDZEZVRPVRLCDZWJWJWFVRWMIZWFWISZWFWEWNWEVQSZWEWDWNWBWDRZABCLTUAZUAUAWHWMWJQLNZWHW
    MPZWJWSWTPWJQLCUBUCWGWSWJWJWDWGWSIZWJWFWDWOWFWEWDWPWQUAUAWDWGQWCDZIZPWDXAPQBWCUDWDWDXCXAWDUEWGWG
    XBWSWGUEAQLUFUGUHUIZUAWJWIWGWFWIRZWGWHSUAUJUKWJWIWHXEWGWHRUAUKULWJWLVRVRWFWFWIWKWFUEWKWIWKQVNAFZ
    DZQVOAFZDZEWIVNVOAQUMXGWGXIWHAQBUNAQCUNUOUPUQUOVRUEUHUIURWEVQVRUSUTWEVREZVQPWEVRVQPPXJLBDZWMEZVQ
    XJXKWMXJWDXKXJWEWDWEVRSZWQUAZABLVAZUAVRWMXJXJWEWNXMWRUAZWEVRRZUJVBLVPDZVQPXLVQPLVPVCXRXLVQVQXRLX
    FDZLXHDZEXLVNVOALUMXSXKXTWMALBUNALCUNUOUPVQUEUHUIUAWEVRVQUSUTVDVRVTWEXJVTPZWEVRVTPPXJVEBDZVECDZP
    VEFZVFZPYAXJQYDXJWGWHPZPZXJQYDDZPXJWGEZWHPYGWMWHYILQNZWMWHPZYIYJYKPYILQCUBUCWSYJYIWSYJIYIQLVGUCW
    GWSYIYIWDXAYIXJWDXJWGSZXNUAXDUAXJWGRUJUJUKVRWMYIYIXJWNYLXPUAYIXJVRYLXQUAUJUKXJWGWHUSUTXJXJYFYHXJ
    UEZYHYFYHQYBVEFZDZQYCVEFZDZPYFYBYCVEQVHYOWGYQWHVEQBUNVEQCUNUHUPUQUHUIVIXJXJYEVTYMVTYEVEBCVJZUQUH
    UIWEVRVTUSUTWEVTEZVRPWEVTVRPPYSWDWMEVRYSWDWMYSWEWDWEVTSWQUAZXKWMYSYSYEXKWMPZYSVTPYSYEPWEVTRYSYSV
    TYEYSUEYRUHUIYELYDDZPYEUUAPLYDVKYEYEUUBUUAYEUEUUBLYNDZLYPDZPUUAYBYCVELVHUUCXKUUDWMVELBUNVELCUNUH
    UPUHUIUAYSWDXKYTXOUAUKVBABCLVLUAWEVTVRUSUTVDVBVM $.
$}

$( q14_27: PM *14.27, Vol. I (1910) p. 192: |- :. E!(ix)(ph x) . -> : ph x <->_x ps x . <-> . (ix)(ph x) = (ix)(ps x). $)
${
  $d i m $.
  $d i n $.
  $d i ps $.
  $d i v $.
  $d i x $.
  $d m n $.
  $d m o $.
  $d m ph $.
  $d m ps $.
  $d m v $.
  $d m x $.
  $d m y $.
  $d m z $.
  $d n o $.
  $d n ph $.
  $d n ps $.
  $d n x $.
  $d n y $.
  $d n z $.
  $d o ph $.
  $d o ps $.
  $d o v $.
  $d o vb $.
  $d o x $.
  $d o y $.
  $d o z $.
  $d ph v $.
  $d ph vb $.
  $d ps v $.
  $d ps vb $.
  $d ps x $.
  $d v vb $.
  $d v x $.
  $d vb x $.
  $d y z $.
  q14_27 $p |- ( ( descex ph ) -> ( ( fiff ph ps ) <-> ( desc2 ph ps ( \ y . ( \ z . ( y = z ) ) ) ) ) ) $=
    ( wfiff wident tlam tlam2 wdesc2 wb wdescex v.x v.m t2_08 wa wi v.i t3_26 t3_27 qsyl v.n
    wap fiff-at t4_21 qiffMp cv-refl bt-ident-l cv-iff cv-imp cv-mp qcomp t4_22 cv-sym ded-fiff
    desceq-from wall df-fiff v.v bt-iff0 cv-bap0 cv-red0 cv-trans cv-cbv0 cv-and t3_3 ax-mp v.o
    v.vb wex desceq-to cv-all0 bt-and0 cv-ball00 cv-bvac0 bt-ident-r ded-ex ded-iffi ded-descex
    )
    CDEZCDAABFBGHIZJCKZLCMWANVSVTWACLMFZLGZEZOZWEVSOZVTPWEVSVTPPWFWDDQMFZQGZEZOZVTWFWDWIWFWEWDWEVSRW
    AWDSTZWFUADWHWFUADUBZUAMFZJZPWFWLUAWHUBZJZPWFWLUACUBZJZWQWMJZOWNWFWRWSWFWQWLJZWRWFVSWTWEVSSUACDU
    CTWTWRWQWLUDUETWFWDWSWKWDWQUAWCUBZJZPWDWSPUACWCUCWDWDXBWSWDUFZWQWQXAWMWQUFZLUAMUGUHUIUJTUKWLWQWM
    ULTWFWFWNWPWFUFWLWLWMWOWLUFZWOWMQUAMUGUMUHUIUJUNUKWDDWCEZOZVTPWJVTPLABCDMUOXGWJVTVTWDWDXFWIXCXFQ
    DUBZQWCUBZJZQGZUPZWIQDWCUQXLLDUBZLWHUBZJZLGZUPZWIXLURDUBZURMFZJZURGUPZXQXJXTQURURXKUBURXHQGUBZUR
    XIQGUBZJXTXHXIQURUSYBXRYCXSQURDUTYCURWHUBXSXIWGQURLQMUGVAQURMUGVBUHVBVCXQYAXOXTLURURXPUBURXMLGUB
    ZURXNLGUBZJXTXMXNLURUSYDXRYEXSLURDUTYEURWCUBXSXNWBLURQLMUGVALURMUGVBUHVBVCUMVBWIXQLDWHUQUMVBVBVD
    VTUFUIUJTWEVSVTVEVFWEVTOZVSPWEVTVSPPVSYFVGCLVHFLGZEZDYGEZOVHGZYFVTYJVIWEVTSLABCDVHVJTYFCLVGFLGZE
    ZDYKEZOZOZVSPYFVGYJUBZOZVSPYOUACDYOWQUAVGFZJZYRWLJZOWTYOYSYTYOYLYSYOYNYLYFYNSZYLYMRTYLWQUAYKUBZJ
    ZPYLYSPUACYKUCYLYLUUCYSYLUFWQWQUUBYRXDLUAVGUGZUHUIUJTYOWLYRJZYTYOYMUUEYOYNYMUUAYLYMSTYMWLUUBJZPY
    MUUEPUADYKUCYMYMUUFUUEYMUFWLWLUUBYRXEUUDUHUIUJTUUEYTWLYRUDUETUKWQYRWLULTUNYOYQVSVSYFYFYNYPYFUFYN
    URCUBZURVGFZJZURGUPZXRUUHJZURGUPZOZYPYLUUJYMUULYLUUGURYKUBZJZURGUPUUJURCYKUQUUOUUIURUUGUUGUUNUUH
    UUGUFLURVGUGZUHVKVBYMXRUUNJZURGUPUULURDYKUQUUQUUKURXRXRUUNUUHXRUFUUPUHVKVBVDYPUUMYPVGYHVHGUBZVGY
    IVHGUBZOUUMYHYIVHVGVLUURUUJUUSUULUURVGUUGURYGUBZJZURGUPZVHGUBZUUJYHUVBVHVGURCYGUQVAUVCVGUVAVHGUB
    ZURGUPUUJUVAVHVGURVMUVDUUIURUVDVGUUGVHGUBZVGUUTVHGUBZJUUIUUGUUTVHVGUSUVEUUGUVFUUHUUGVHVGVNUVFVGU
    RVHFZVHGUBUUHUUTUVGVHVGLURVHUGVAVHVGURVOVBZUHVBVKVBVBUUSVGXRUUTJZURGUPZVHGUBZUULYIUVJVHVGURDYGUQ
    VAUVKVGUVIVHGUBZURGUPUULUVIVHVGURVMUVLUUKURUVLVGXRVHGUBZUVFJUUKXRUUTVHVGUSUVMXRUVFUUHXRVHVGVNUVH
    UHVBVKVBVBVDVBUMVBVDVSUFUIUJVPWEVTVSVEVFVQVR $.
$}

$( q14_32: PM *14.32, Vol. I (1910) p. 194: |- :. E!(ix)(ph x) . <-> : [(ix)(ph x)] . ~ch(ix)(ph x) . <-> . ~{[(ix)(ph x)] . ch(ix)(ph x)}. $)
${
  $d ch m $.
  $d ch y $.
  $d m ph $.
  $d m x $.
  $d m y $.
  q14_32 $p |- ( ( descex ph ) <-> ( ( desc ph ( \ y . -. ( ch y ) ) ) <-> -. ( desc ph ch ) ) ) $=
    ( wdescex wap wn tlam wdesc wb v.x v.m t2_08 wident wfiff wa t3_27 wi desc-at cv-refl
    cv-bneg0 cv-bap0 cv-neg cv-trans cv-iff cv-imp cv-mp qsyl t4_11 qiffMp t4_21 qcomp t4_22
    ded-descex t3_26 descex-from ded-desc t3_3 ax-mp ded-iffr cv-sym cv-and ded-cases qiffI )
    BDZBACEZFAGZHZBCHZFZIZVJVDJBKVDLVDBJKMJGNZOZVGKCEZFZIZVNVIIZOVJVLVOVPVLVKVOVDVKPZVKVGKVFEZIZQVKV
    OQJBVFKRVKVKVSVOVKSZVGVGVRVNVGSVRKVEAGEZFVNVEAKTWAVMAKCUAUBUCZUDUEUFUGVLVIVNIZVPVLVHVMIZWCVLVKWD
    VQJBCKRUGWDWCVHVMUHUIUGWCVPVIVNUJUIUGUKVGVNVIULUGUMVHVDVJVJVHOZVDQVJVHVDQQVDWEJBCKVJVHPWEVKVMOZO
    ZVKVDWGWFVKWEWFPVKVMUNUGJBKUOZUGUPVJVHVDUQURVJVIOZVDQVJVIVDQQVDWIJBVFKVGVIWIWIVJVJVJVIUNVJLUGVJV
    IPUSWIVKVNOZOZVDQWIVKVROZOZVDQWKVKVDWKWJVKWIWJPVKVNUNUGWHUGWKWMVDVDWIWIWJWLWISVKVKVNVRVTVRVNWBUT
    VAVAVDSUEUFUPVJVIVDUQURVBVC $.
$}

$( q14_332: PM *14.332, Vol. I (1910) p. 195: |- :: E!(ix)(ph x) . -> :. [(ix)(ph x)] . p <-> ch(ix)(ph x) . <-> : p . <-> . [(ix)(ph x)] . ch(ix)(ph x). $)
${
  $d ch m $.
  $d ch y $.
  $d m p $.
  $d m ph $.
  $d m x $.
  $d m y $.
  $d p y $.
  q14_332 $p |- ( ( descex ph ) -> ( ( desc ph ( \ y . ( p <-> ( ch y ) ) ) ) <-> ( p <-> ( desc ph ch ) ) ) ) $=
    ( wap wb tlam wdesc wdescex v.x v.m t2_08 wident wfiff wa wi t3_26 t3_27 qsyl desc-at
    cv-refl bt-iff0 cv-bvac0 cv-bap0 cv-iff cv-trans cv-imp cv-mp ded-iff t4_21 qiffMp qcomp
    t4_22 t3_3 ax-mp ded-iffr ded-iffi ded-descex )
    CABDEZFBGZHZACDHZFZFCIZJCKVDLVAVCVDCJKMJGNZOZVFVAOZVCPVFVAVCPPVGAKDEZFZVHVBFZOVCVGVIVJVAVIVGVGVE
    VAVIFZVGVFVEVFVAQVDVERZSZVEVAKUTEZFZPVEVKPJCUTKTVEVEVOVKVEUAVAVAVNVIVAUAVNKABGEZKUSBGEZFVIAUSBKU
    BVPAVQVHABKUCBKDUDUEUFUEUGUHZSVFVARUIVGVBVHFZVJVGVEVSVMJCDKTZSVSVJVBVHUJUKSULAVHVBUMSVFVAVCUNUOV
    FVCOZVAPVFVCVAPPVAVIWAWAVEVKWAVFVEVFVCQVLSZVRSWAVCVSOVIWAVCVSVFVCRWAVEVSWBVTSULAVBVHUMSUPVFVCVAU
    NUOUQUR $.
$}

$( q20_11: PM *20.11, Vol. I (1910) p. 200: |- :. ps x . <->_x . ch x : -> : f{z^(ps z)} . <-> . f{z^(ch z)}. f is the variable ph'. $)
${
  $d ch g! $.
  $d ch i $.
  $d ch m $.
  $d ch v $.
  $d ch w! $.
  $d ch x $.
  $d ch x! $.
  $d g! i $.
  $d g! m $.
  $d g! ph' $.
  $d g! ps $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d i m $.
  $d i ps $.
  $d i v $.
  $d i x $.
  $d m ph' $.
  $d m ps $.
  $d m x $.
  $d ph' w! $.
  $d ph' x! $.
  $d ps v $.
  $d ps w! $.
  $d ps x $.
  $d ps x! $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d w! x $.
  $d w! x! $.
  $d x x! $.
  q20_11 $p |- ( ( fiff ps ch ) -> ( ( cls ph' ps ) <-> ( cls ph' ch ) ) ) $=
    ( wcls wfiff wa wi v.g_p v.x v.w_p wapp1 tlam wap-p1 tlam-p1 wex-p1 t3_27 cv-refl df-cls
    cv-imp cv-mp v.i v.m wap wb t3_26 qsyl fiff-at cv-bapp0 cv-iff t2_08 qcomp t4_22 cv-sym
    ded-fiff wall df-fiff v.v bt-iff0 cv-red0 cv-trans cv-bap0 cv-cbv0 cv-and some-p1 bt-and1
    cv-red1 cv-ball10 bt-iff1 cv-bapp1 cv-bvac1 cv-all0 cv-bap1 v.x_p wn wall-p1 df-ex-p1
    cv-bneg1 cv-neg cv-cbv1 ded-ex-p1 t3_3 ax-mp t4_21 qiffMp ded-iffi )
    ACDZBCDZABEZWHWFFZWGGWHWFWGGGWGWIHIJKILZAEZJCMZFJNZWIWFGWIWMOZGWHWFPWIWIWFWNWIQZIJACRSTWIIHKZILZ
    AEZHCMZFZFZWJBEZWLFJNZOZGWIHWMMZFZWGGXAWQBEZWSFZXDXAUAHKZUALZBEZWSFZGXAXHGXAXKWSXAUBXJBXAUBHKZUB
    BUCZUDZGXAUBXJUCZXNUDZGXAXMUBAUCZUDZXRXNUDZFXOXAXSXTXAWRXSXAWTWRWIWTPZWRWSUEUFWRUBWQUCZXRUDZGWRX
    SGUBWQAUGWRWRYCXSWRQYBXMXRXRIUBHUHZXRQZUISTUFXAWHXTXAWIWHWIWTUEWIWHWHWHWFUEWHUJZUFUFUBABUGZUFUKX
    MXRXNULUFXAXAXOXQXAQZXMXPXNXNXPXMUAUBHUHUMZXNQZUISTUNXAWTWSYAWRWSPUFUKXAXAXLXHYHXKXGWSWSXKIXJUCZ
    IBUCZUDZILZUOZXGIXJBUPYOUAWQUCZUABUCZUDZUALZUOZXGYOUQHKZUQBUCZUDZUQLUOZYTYMUUCIUQUQYNUCUQYKILUCZ
    UQYLILUCZUDUUCYKYLIUQURUUEUUAUUFUUBUUEUQWQUCZUUAYKWPIUQUAIHUHUSIUQHUHZUTZIUQBVAUIUTVBYTUUDYRUUCU
    AUQUQYSUCUQYPUALUCZUQYQUALUCZUDUUCYPYQUAUQURUUJUUAUUKUUBUUJUQXJUCUUAYPXIUAUQIUAHUHUSUAUQHUHUTZUA
    UQBVAUIUTVBUMUTXGYTUAWQBUPUMUTUTWSQZVCSTHXCMZXDGXHXDGHXCVDUUNXHXDXDUUNUUDWSFZXHUUNHXBJNZMZHWLJNZ
    MZFUUOXBWLJHVEUUQUUDUUSWSUUQHUQWJUCZUUBUDZUQLUOZJNZMZUUDXBUVBJHUQWJBUPZVFUVDHUVAJNZMZUQLUOUUDUVA
    UQJHVGUVGUUCUQUVGHUUTJNZMZHUUBJNZMZUDUUCUUTUUBJHVHUVIUUAUVKUUBUVIHUQJKZJNZMZUUAUUTUVLJHIUQJUHZVF
    UQJHVIZUTZUUBJHVJZUIUTVKUTUTJHCVLZVCUTZUUDXGWSWSUUDUUGUUBUDZUQLUOZXGUUCUWAUQUUAUUGUUBUUBUUGUUAUU
    HUMZUUBQZUIVKXGUWBUQWQBUPZUMUTUUMVCUTXDQSTUFXAXFXDWGWIWIWTXEWOWTUUAUQAUCZUDZUQLUOZWSFZXEWRUWHWSW
    SWRUUGUWFUDZUQLUOZUWHUQWQAUPZUWJUWGUQUUGUUAUWFUWFUUHUWFQZUIVKUTUUMVCXEUWIXEHWKJNZMZUUSFUWIWKWLJH
    VEUWOUWHUUSWSUWOHUUTUWFUDZUQLUOZJNZMZUWHWKUWQJHUQWJAUPZVFUWSHUWPJNZMZUQLUOUWHUWPUQJHVGUXBUWGUQUX
    BUVIHUWFJNZMZUDUWGUUTUWFJHVHUVIUUAUXDUWFUVQUWFJHVJZUIUTVKUTUTUVSVCUTZUMUTVCXDVMXCMZVNZVMNZVOZVNZ
    WGVMXCVPUXKIVMKILZBEZVMCMZFVMNZOZWGUXKJUXOMZVNZJNZVOZVNZUXPUXJUXTUXJUUOVNZHNVOZUXTUXHUYBVMHHUXIM
    HUXGVMNMZVNUYBUXGVMHVQUYDUUOUYDHUQVMKZUUBUDZUQLUOZUXNFZVMNMZUUOUXGUYHVMHUXGVMUUPMZVMUURMZFUYHXBW
    LJVMVEUYJUYGUYKUXNUYJVMUVCMZUYGXBUVBJVMUVEVFUYLVMUVFMZUQLUOUYGUVAUQJVMVGUYMUYFUQUYMVMUVHMZVMUVJM
    ZUDUYFUUTUUBJVMVHUYNUYEUYOUUBUYNVMUVMMUYEUUTUVLJVMUVOVFUQJVMVIUTZUUBJVMVJUIUTVKUTUTJVMCVLZVCUTVF
    UYIHUYGVMNMZHUXNVMNZMZFUUOUYGUXNVMHVEUYRUUDUYTWSUYRHUYFVMNMZUQLUOUUDUYFUQVMHVGVUAUUCUQVUAHUYEVMN
    ZMZHUUBVMNZMZUDUUCUYEUUBVMHVHVUCUUAVUEUUBUQVMHVIZUUBVMHVJUIUTVKUTVMHCVLZVCUTUTVRUTVSUXTUYCUXRUYB
    JHHUXSMHUXQJNMZVNUYBUXQJHVQVUHUUOVUHHUVLUUBUDZUQLUOZWLFZJNMZUUOUXQVUKJHUXQJUXMVMNMZJUYSMZFVUKUXM
    UXNVMJVEVUMVUJVUNWLVUMJUQUXLUCZUUBUDZUQLUOZVMNMZVUJUXMVUQVMJUQUXLBUPVFVURJVUPVMNMZUQLUOVUJVUPUQV
    MJVGVUSVUIUQVUSJVUOVMNMZJVUDMZUDVUIVUOUUBVMJVHVUTUVLVVAUUBVUTJVUBMUVLVUOUYEVMJIUQVMUHVFUQVMJVIUT
    ZUUBVMJVJUIUTVKUTUTVMJCVLZVCUTVFVULHVUJJNMZUUSFUUOVUJWLJHVEVVDUUDUUSWSVVDHVUIJNMZUQLUOUUDVUIUQJH
    VGVVEUUCUQVVEUVNUVKUDUUCUVLUUBJHVHUVNUUAUVKUUBUVPUVRUIUTVKUTUVSVCUTUTVRUTVSUMUTVRUXPUYAJUXOVPUMU
    TWGUXPIVMBCRUMUTUTSTVTWHWFWGWAWBWHWGFZWFGWHWGWFGGWFVVFHXCVVFWGGVVFXDGWHWGPVVFVVFWGXDVVFQZIJBCRST
    VVFXHFZWNGVVFUUNFZWFGVVHWTWNVVHXJAEZWSFZGVVHWTGVVHVVJWSVVHUBXJAVVHXSGVVHXPXRUDZGVVHXOXNXRUDZFXSV
    VHXOVVMVVHXGXOVVHXHXGVVFXHPZXGWSUEUFXGYBXNUDZGXGXOGUBWQBUGXGXGVVOXOXGQYBXMXNXNYDYJUISTUFVVHXTVVM
    VVHWHXTVVHVVFWHVVFXHUEVVFWHWHWHWGUEYFUFUFYGUFXTVVMXRXNWCWDUFUKXMXNXRULUFVVHVVHXSVVLVVHQZXMXPXRXR
    YIYEUISTUNVVHXHWSVVNXGWSPUFUKVVHVVHVVKWTVVPVVJWRWSWSVVJYKIAUCZUDZILZUOZWRIXJAUPVVTYPUAAUCZUDZUAL
    ZUOZWRVVTUWHVWDVVRUWGIUQUQVVSUCUUEUQVVQILUCZUDUWGYKVVQIUQURUUEUUAVWEUWFUUIIUQAVAUIUTVBVWDUWHVWBU
    WGUAUQUQVWCUCUUJUQVWAUALUCZUDUWGYPVWAUAUQURUUJUUAVWFUWFUULUAUQAVAUIUTVBUMUTWRVWDUAWQAUPUMUTUTUUM
    VCSTXEWNGWTWNGHWMVDXEWTWNWNXEUWIWTUXFUWHWRWSWSUWHUWKWRUWGUWJUQUUAUUGUWFUWFUWCUWMUIVKWRUWKUWLUMUT
    UUMVCUTWNQSTUFVVHVVIWNWFVVFVVFXHUUNVVGXHUUOUUNXGUUDWSWSXGUWBUUDUWEUWAUUCUQUUGUUAUUBUUBUUHUWDUIVK
    UTUUMVCUUNUUOUVTUMUTVCWNVMWMMZVNZVMNZVOZVNZWFVMWMVPVWKUXLAEZUXNFVMNZOZWFVWKJVWMMZVNZJNZVOZVNZVWN
    VWJVWRVWJUWIVNZHNVOZVWRVWHVWTVMHHVWIMHVWGVMNMZVNVWTVWGVMHVQVXBUWIVXBHUYEUWFUDZUQLUOZUXNFZVMNMZUW
    IVWGVXEVMHVWGVMUWNMZUYKFVXEWKWLJVMVEVXGVXDUYKUXNVXGVMUWRMZVXDWKUWQJVMUWTVFVXHVMUXAMZUQLUOVXDUWPU
    QJVMVGVXIVXCUQVXIUYNVMUXCMZUDVXCUUTUWFJVMVHUYNUYEVXJUWFUYPUWFJVMVJUIUTVKUTUTUYQVCUTVFVXFHVXDVMNM
    ZUYTFUWIVXDUXNVMHVEVXKUWHUYTWSVXKHVXCVMNMZUQLUOUWHVXCUQVMHVGVXLUWGUQVXLVUCHUWFVMNZMZUDUWGUYEUWFV
    MHVHVUCUUAVXNUWFVUFUWFVMHVJUIUTVKUTVUGVCUTUTVRUTVSVWRVXAVWPVWTJHHVWQMHVWOJNMZVNVWTVWOJHVQVXOUWIV
    XOHUVLUWFUDZUQLUOZWLFZJNMZUWIVWOVXRJHVWOJVWLVMNMZVUNFVXRVWLUXNVMJVEVXTVXQVUNWLVXTJVUOUWFUDZUQLUO
    ZVMNMZVXQVWLVYBVMJUQUXLAUPVFVYCJVYAVMNMZUQLUOVXQVYAUQVMJVGVYDVXPUQVYDVUTJVXMMZUDVXPVUOUWFVMJVHVU
    TUVLVYEUWFVVBUWFVMJVJUIUTVKUTUTVVCVCUTVFVXSHVXQJNMZUUSFUWIVXQWLJHVEVYFUWHUUSWSVYFHVXPJNMZUQLUOUW
    HVXPUQJHVGVYGUWGUQVYGUVNUXDUDUWGUVLUWFJHVHUVNUUAUXDUWFUVPUXEUIUTVKUTUVSVCUTUTVRUTVSUMUTVRVWNVWSJ
    VWMVPUMUTWFVWNIVMACRUMUTUTSTVTWHWGWFWAWBWE $.
$}

$( q20_111: PM *20.111, Vol. I (1910) p. 200: |- :. f(ph!z^) . <->_ph . g(ph!z^) : -> : f{z^(ph!z)} . <->_ph . g{z^(ph!z)}. f and g are the variables ph' and ps'. $)
${
  $d g! h! $.
  $d g! ph' $.
  $d g! ps' $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! z $.
  $d h! ph' $.
  $d h! ps' $.
  $d h! v $.
  $d h! w! $.
  $d h! x $.
  $d h! x! $.
  $d h! z $.
  $d ph! ph' $.
  $d ph! ps' $.
  $d ph! v $.
  $d ph! w! $.
  $d ph! x! $.
  $d ph' w! $.
  $d ph' x! $.
  $d ps' w! $.
  $d ps' x! $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v z $.
  $d w! x $.
  $d w! x! $.
  $d w! z $.
  $d x x! $.
  $d x z $.
  $d x! z $.
  q20_111 $p |- ( ( fiff ph' ps' ) -> ( fiff ( \ ph! . ( cls ph' ( \ z . ( ph! z ) ) ) ) ( \ ph! . ( cls ps' ( \ z . ( ph! z ) ) ) ) ) ) $=
    ( wfiff-p1 v.w_p wapp1 tlam wcls wb tlam-p1 wall-p1 wi v.h_p wap-p1 wa v.g_p v.x wfiff
    wex-p1 t3_27 cv-refl df-cls cv-imp cv-mp t3_26 qsyl t2_08 df-fiff-p1 ax-10.1-p1 bt-iff1
    cv-bap1 cv-iff cv-trans ded-iff qcomp some-p1 v.v wap wall bt-and1 df-fiff cv-red1
    cv-ball10 cv-bapp0 cv-bapp1 cv-bvac1 cv-all0 cv-and cv-sym v.x_p wn df-ex-p1 cv-bneg1
    cv-neg cv-cbv1 ded-ex-p1 t3_3 ax-mp ded-iffr ded-iffi bt-iff0 cv-cbv0 cv-all1 cv-ball11
    q10_11_21-p1 )
    CDEZAFGAHZCIZWHDIZJZFKZLZMWGABGAHZCIZBKZWNDIZBKZEZMWGNWLWGANGAHZCIZWTDIZJZMWGNWLOZMXAXBWGWGXAPZX
    BMWGXAXBMMXBXEQRFGZRHZWTSZFCOZPFKZXEXAMXEXJTZMWGXAUAXEXEXAXKXEUBZRFWTCUCUDUEXERQGZRHZWTSZQCOZPZP
    ZXHFDOZPFKZTZMXEQXJOZPZXBMXRXOQDOZPZYAXRXOYDXRXQXOXEXQUAZXOXPUFUGXPYDXRXRXIXSJFKZLZXPYDJZXRWGMXR
    YHMXRXEWGXEXQUFXEWGWGWGXAUFWGUHZUGUGXRXRWGYHXRUBFCDUIZUDUEYHQYGOZMYHYIMQYGUJYHYHYLYIYHUBYLQXIFKZ
    OZQXSFKZOZJYIXIXSFQUKYNXPYPYDFQCULZFQDULZUMUNUDUEZUGXRXQXPYFXOXPUAUGUOUPQXTOZYAMYEYAMQXTUQYTYEYA
    YAYTURQGZURWTUSZJZURHUTZYDPZYEYTQXHFKZOZYPPUUEXHXSFQVAUUGUUDYPYDUUGQURXGUSZUUBJZURHUTZFKZOZUUDXH
    UUJFQURXGWTVBZVCUULQUUIFKZOZURHUTUUDUUIURFQVDUUOUUCURUUOQUUHFKZOZQUUBFKZOZJUUCUUHUUBFQUKUUQUUAUU
    SUUBUUQQURFGZFKZOZUUAUUHUUTFQRURFVEZVCURFQVFZUNUUBFQVGZUMUNVHUNUNZYRVIUNZUUDXOYDYDUUDURXNUSZUUBJ
    ZURHUTZXOUUCUVIURUUAUVHUUBUUBUVHUUARURQVEZVJUUBUBZUMVHXOUVJURXNWTVBZVJUNZYDUBZVIUNYAUBUDUEUGXRYC
    YAXBXEXEXQYBXLXQUUDXPPZYBXOUUDXPXPXOUVJUUDUVMUVIUUCURUVHUUAUUBUUBUVKUVLUMVHUNZXPUBZVIYBUVPYBUUGY
    NPUVPXHXIFQVAUUGUUDYNXPUVFYQVIUNZVJUNVIYAVKXTOZVLZVKKZLZVLZXBVKXTVMUWDRVKGZRHZWTSZVKDOZPVKKZTZXB
    UWDFUWIOZVLZFKZLZVLZUWJUWCUWNUWCUUEVLZQKLZUWNUWAUWPVKQQUWBOQUVTVKKOZVLUWPUVTVKQVNUWRUUEUWRQURVKG
    ZUUBJZURHUTZUWHPZVKKOZUUEUVTUXBVKQUVTVKUUFOZVKYOOZPUXBXHXSFVKVAUXDUXAUXEUWHUXDVKUUKOZUXAXHUUJFVK
    UUMVCUXFVKUUNOZURHUTUXAUUIURFVKVDUXGUWTURUXGVKUUPOZVKUUROZJUWTUUHUUBFVKUKUXHUWSUXIUUBUXHVKUVAOUW
    SUUHUUTFVKUVCVCURFVKVFUNZUUBFVKVGUMUNVHUNUNZFVKDULZVIUNVCUXCQUXAVKKOZQUWHVKKZOZPUUEUXAUWHVKQVAUX
    MUUDUXOYDUXMQUWTVKKOZURHUTUUDUWTURVKQVDUXPUUCURUXPQUWSVKKZOZQUUBVKKZOZJUUCUWSUUBVKQUKUXRUUAUXTUU
    BURVKQVFZUUBVKQVGUMUNVHUNZVKQDULZVIUNUNVOUNVPUWNUWQUWLUWPFQQUWMOQUWKFKOZVLUWPUWKFQVNUYDUUEUYDQUU
    TUUBJZURHUTZXSPZFKOZUUEUWKUYGFQUWKFUWGVKKOZFUXNOZPUYGUWGUWHVKFVAUYIUYFUYJXSUYIFURUWFUSZUUBJZURHU
    TZVKKOZUYFUWGUYMVKFURUWFWTVBVCUYNFUYLVKKOZURHUTUYFUYLURVKFVDUYOUYEURUYOFUYKVKKOZFUXSOZJUYEUYKUUB
    VKFUKUYPUUTUYQUUBUYPFUXQOZUUTUYKUWSVKFRURVKVEVCURVKFVFZUNUUBVKFVGUMUNVHUNUNZVKFDULZVIUNVCUYHQUYF
    FKOZYPPUUEUYFXSFQVAVUBUUDYPYDVUBQUYEFKOZURHUTUUDUYEURFQVDVUCUUCURVUCUVBUUSJUUCUUTUUBFQUKUVBUUAUU
    SUUBUVDUVEUMUNVHUNZYRVIUNUNVOUNVPVJUNVOUWJUWOFUWIVMVJUNXBUWJRVKWTDUCVJUNUNUDUEVQWGXAXBVRVSWGXBPZ
    XAMWGXBXAMMXAVUEQXTVUEXBMVUEYAMWGXBUAVUEVUEXBYAVUEUBZRFWTDUCUDUEVUEYEPZXKMVUEYTPZXAMVUGXQXKVUGXO
    XPVUGYEXOVUEYEUAZXOYDUFUGXPYDVUGVUGYHYIVUGWGMVUGYHMVUGVUEWGVUEYEUFVUEWGWGWGXBUFYJUGUGVUGVUGWGYHV
    UGUBYKUDUEYSUGVUGYEYDVUIXOYDUAUGVTUPYBXKMXQXKMQXJUQYBXQXKXKYBUVPXQUVSUUDXOXPXPUVNUVRVIUNXKUBUDUE
    UGVUGVUHXKXAVUEVUEYEYTVUFYEUUEYTXOUUDYDYDUVQUVOVIYTUUEUVGVJUNVIXKVKXJOZVLZVKKZLZVLZXAVKXJVMVUNUW
    GVKCOZPVKKZTZXAVUNFVUPOZVLZFKZLZVLZVUQVUMVVAVUMUVPVLZQKLZVVAVUKVVCVKQQVULOQVUJVKKOZVLVVCVUJVKQVN
    VVEUVPVVEQUXAVUOPZVKKOZUVPVUJVVFVKQVUJUXDVKYMOZPVVFXHXIFVKVAUXDUXAVVHVUOUXKFVKCULZVIUNVCVVGUXMQV
    UOVKKZOZPUVPUXAVUOVKQVAUXMUUDVVKXPUYBVKQCULZVIUNUNVOUNVPVVAVVDVUSVVCFQQVUTOQVURFKOZVLVVCVURFQVNV
    VMUVPVVMQUYFXIPZFKOZUVPVURVVNFQVURUYIFVVJOZPVVNUWGVUOVKFVAUYIUYFVVPXIUYTVKFCULZVIUNVCVVOVUBYNPUV
    PUYFXIFQVAVUBUUDYNXPVUDYQVIUNUNVOUNVPVJUNVOVUQVVBFVUPVMVJUNXAVUQRVKWTCUCVJUNUNUDUEVQWGXBXAVRVSWA
    WGWGXCXDWGUBZXCUWSURNGZJZURHUTZVUOPZVLZVKKZLZVLZVWAUWHPZVLZVKKZLZVLZJZXDXAVWFXBVWKXAUWSURHZWTSZV
    UOPVKKZTZVWFURVKWTCUCVWPFVWOOZVLZFKLZVLVWFFVWOVMVWSVWEVWSUUTVVSJZURHZUTZXIPZVLZFKLZVWEVWRVXDFVWQ
    VXCVWQXFRWTUSZJZRHUTZXIPZVXCVWQFVWNVKKOZVVPPVXIVWNVUOVKFVAVXJVXHVVPXIVXJFRVWMUSZVXFJZRHUTZVKKOZV
    XHVWNVXMVKFRVWMWTVBVCVXNFVXLVKKOZRHUTVXHVXLRVKFVDVXOVXGRVXOFVXKVKKZOZFVXFVKKOZJVXGVXKVXFVKFUKVXQ
    XFVXRVXFVXQFUWEVKKZOXFVXKUWEVKFURRVKVEZVCRVKFVFUNVXFVKFVGUMUNVHUNUNZVVQVIUNVXHVXBXIXIVXHXFRNGZJZ
    RHUTZVXBVXGVYCRXFXFVXFVYBXFUBARNVEUMVHVXBVYDVWTVYCURRRVXAUSRUUTURHUSZRVVSURHUSZJVYCUUTVVSURRWBVY
    EXFVYFVYBURRFVEZURRNVEUMUNWCVJUNZXIUBVIUNVOWDVWEVXEVWCVXDVKFFVWDOFVWBVKKOZVLVXDVWBVKFVNVYIVXCVYI
    FVWAVKKOZVVPPVXCVWAVUOVKFVAVYJVXBVVPXIVYJFVVTVKKOZURHUTVXBVVTURVKFVDVYKVWTURVYKUYRFVVSVKKOZJVWTU
    WSVVSVKFUKUYRUUTVYLVVSUYSVVSVKFVGUMUNVHUNZVVQVIUNVOUNVPVJUNVOUNUNXBVWNUWHPVKKZTZVWKURVKWTDUCVYOF
    VYNOZVLZFKLZVLVWKFVYNVMVYRVWJVYRVXBXSPZVLZFKLZVWJVYQVYTFVYPVYSVYPVXHXSPZVYSVYPVXJUYJPWUBVWNUWHVK
    FVAVXJVXHUYJXSVYAVUAVIUNVXHVXBXSXSVYHXSUBVIUNVOWDVWJWUAVWHVYTVKFFVWIOFVWGVKKOZVLVYTVWGVKFVNWUCVY
    SWUCVYJUYJPVYSVWAUWHVKFVAVYJVXBUYJXSVYMVUAVIUNVOUNVPVJUNVOUNUNUMXDVWLXDNWIFKOZNWJFKOZJVWLWIWJFNU
    KWUDVWFWUEVWKWUDNXNWHSZXPPQKZTZFKOZVWFWIWUHFNRQWHCUCVCWUINVKWUGOZVLZVKKLZVLZFKOZVWFWUHWUMFNVKWUG
    VMVCWUNNWULFKOZVLVWFWULFNVNWUOVWEWUONWUKFKOZVKKLVWEWUKFNVKWEWUPVWCVKWUPNWUJFKOZVLVWCWUJFNVNWUQVW
    BWUQNUWSURWHUSZJZURHUTZVUOPZFKOZVWBWUJWVAFNWUJVKWUFQKOZVKXPQKOZPWVAWUFXPQVKVAWVCWUTWVDVUOWVCVKUV
    HWURJZURHUTZQKOZWUTWUFWVFQVKURXNWHVBVCWVGVKWVEQKOZURHUTWUTWVEURQVKVDWVHWUSURWVHVKUVHQKOZVKWURQKO
    ZJWUSUVHWURQVKUKWVIUWSWVJWURWVIVKUUAQKOUWSUVHUUAQVKUVKVCURQVKVFUNWURQVKVGUMUNVHUNUNZQVKCULVIUNVC
    WVBNWUTFKOZNVUOFKOZPVWBWUTVUOFNVAWVLVWAWVMVUOWVLNWUSFKOZURHUTVWAWUSURFNVDWVNVVTURWVNNUWSFKOZNWUR
    FKOZJVVTUWSWURFNUKWVOUWSWVPVVSUWSFNVGWVPNUVAOVVSWURUUTFNAURFVEVCURFNVFUNUMUNVHUNZVUOFNVGVIUNUNVO
    UNWDUNVOUNUNUNWUENWUFYDPQKZTZFKOZVWKWJWVSFNRQWHDUCVCWVTNVKWVROZVLZVKKLZVLZFKOZVWKWVSWWDFNVKWVRVM
    VCWWENWWCFKOZVLVWKWWCFNVNWWFVWJWWFNWWBFKOZVKKLVWJWWBFNVKWEWWGVWHVKWWGNWWAFKOZVLVWHWWAFNVNWWHVWGW
    WHNWUTUWHPZFKOZVWGWWAWWIFNWWAWVCVKYDQKOZPWWIWUFYDQVKVAWVCWUTWWKUWHWVKQVKDULVIUNVCWWJWVLNUWHFKOZP
    VWGWUTUWHFNVAWVLVWAWWLUWHWVQUWHFNVGVIUNUNVOUNWDUNVOUNUNUNUMUNVJUNUDUEWFWGWGWMWSVVRWMFWPOZFWROZJZ
    FKLZWSWKWWOFWIWWMWJWWNWIUWSUUTJZURHUTZVUOPZVLZVKKZLZVLZWWMWIVWMWHSZVUOPVKKZTZWXCURVKWHCUCWXFQWXE
    OZVLZQKLZVLWXCQWXEVMWXIWXBWXIUUAUUTJZURHZUTZXPPZVLZQKLZWXBWXHWXNQWXGWXMWXGXMRWHUSZJZRHUTZXPPZWXM
    WXGQWXDVKKOZVVKPWXSWXDVUOVKQVAWXTWXRVVKXPWXTQVXKWXPJZRHUTZVKKOZWXRWXDWYBVKQRVWMWHVBVCWYCQWYAVKKO
    ZRHUTWXRWYARVKQVDWYDWXQRWYDQVXPOZQWXPVKKOZJWXQVXKWXPVKQUKWYEXMWYFWXPWYEQVXSOXMVXKUWEVKQVXTVCRVKQ
    VFUNWXPVKQVGUMUNVHUNUNZVVLVIUNWXRWXLXPXPWXRXMXFJZRHUTZWXLWXQWYHRXMXMWXPXFXMUBARFVEUMVHWXLWYIWXJW
    YHURRRWXKUSRUUAURHUSZVYEJWYHUUAUUTURRWBWYJXMVYEXFURRQVEVYGUMUNWCVJUNZUVRVIUNVOWDWXBWXOWWTWXNVKQQ
    WXAOQWWSVKKOZVLWXNWWSVKQVNWYLWXMWYLQWWRVKKOZVVKPWXMWWRVUOVKQVAWYMWXLVVKXPWYMQWWQVKKOZURHUTWXLWWQ
    URVKQVDWYNWXJURWYNUXRQUUTVKKOZJWXJUWSUUTVKQUKUXRUUAWYOUUTUYAUUTVKQVGUMUNVHUNZVVLVIUNVOUNVPVJUNVO
    UNUNWWMWXCWWMFXGWNSZXIPFKZTZBKOZWXCWOWYSBFRFWNCUCVCWYTFVKWYROZVLZVKKLZVLZBKOZWXCWYSXUDBFVKWYRVMV
    CXUEFXUCBKOZVLWXCXUCBFVNXUFWXBXUFFXUBBKOZVKKLWXBXUBBFVKWEXUGWWTVKXUGFXUABKOZVLWWTXUABFVNXUHWWSXU
    HFUWSURWNUSZJZURHUTZVUOPZBKOZWWSXUAXULBFXUAVKWYQFKOZVVHPXULWYQXIFVKVAXUNXUKVVHVUOXUNVKUUHXUIJZUR
    HUTZFKOZXUKWYQXUPFVKURXGWNVBVCXUQVKXUOFKOZURHUTXUKXUOURFVKVDXURXUJURXURUXHVKXUIFKOZJXUJUUHXUIFVK
    UKUXHUWSXUSXUIUXJXUIFVKVGUMUNVHUNUNZVVIVIUNVCXUMFXUKBKOZFVUOBKOZPWWSXUKVUOBFVAXVAWWRXVBVUOXVAFXU
    JBKOZURHUTWWRXUJURBFVDXVCWWQURXVCFUWSBKOZFXUIBKOZJWWQUWSXUIBFUKXVDUWSXVEUUTUWSBFVGXVEFURBGZBKOUU
    TXUIXVFBFAURBVEVCURBFVFUNUMUNVHUNZVUOBFVGVIUNUNVOUNWDUNVOUNUNUNVJUNWJWWRUWHPZVLZVKKZLZVLZWWNWJWX
    DUWHPVKKZTZXVLURVKWHDUCXVNQXVMOZVLZQKLZVLXVLQXVMVMXVQXVKXVQWXLYDPZVLZQKLZXVKXVPXVSQXVOXVRXVOWXRY
    DPZXVRXVOWXTUXOPXWAWXDUWHVKQVAWXTWXRUXOYDWYGUYCVIUNWXRWXLYDYDWYKUVOVIUNVOWDXVKXVTXVIXVSVKQQXVJOQ
    XVHVKKOZVLXVSXVHVKQVNXWBXVRXWBWYMUXOPXVRWWRUWHVKQVAWYMWXLUXOYDWYPUYCVIUNVOUNVPVJUNVOUNUNWWNXVLWW
    NFWYQXSPFKZTZBKOZXVLWQXWDBFRFWNDUCVCXWEFVKXWCOZVLZVKKLZVLZBKOZXVLXWDXWIBFVKXWCVMVCXWJFXWHBKOZVLX
    VLXWHBFVNXWKXVKXWKFXWGBKOZVKKLXVKXWGBFVKWEXWLXVIVKXWLFXWFBKOZVLXVIXWFBFVNXWMXVHXWMFXUKUWHPZBKOZX
    VHXWFXWNBFXWFXUNUXEPXWNWYQXSFVKVAXUNXUKUXEUWHXUTUXLVIUNVCXWOXVAFUWHBKOZPXVHXUKUWHBFVAXVAWWRXWPUW
    HXVGUWHBFVGVIUNUNVOUNWDUNVOUNUNUNVJUNUMWDWSWWPFWPWRUIVJUNUDUE $.
$}

$( q20_12: PM *20.12, Vol. I (1910) p. 201: |- : (Eph) : ph!x . <->_x . ps x : f{z^(ps z)} . <-> . f{z^(ph!z)}. f is the variable ph'. $)
${
  $d f! g! $.
  $d f! ps $.
  $d f! v $.
  $d g! m $.
  $d g! ph! $.
  $d g! ph' $.
  $d g! ps $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! z $.
  $d i m $.
  $d i v $.
  $d m ps $.
  $d m x $.
  $d ph! ph' $.
  $d ph! ps $.
  $d ph! u $.
  $d ph! v $.
  $d ph! w! $.
  $d ph! x! $.
  $d ph' w! $.
  $d ph' x! $.
  $d ps v $.
  $d u v $.
  $d u w! $.
  $d u x! $.
  $d u z $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v z $.
  $d w! x! $.
  $d w! z $.
  $d x! z $.
  q20_12 $p |- ( ex ( \ ph! . ( ( fiff ( \ x . ( ph! x ) ) ps ) /\ ( ( cls ph' ps ) <-> ( cls ph' ( \ z . ( ph! z ) ) ) ) ) ) ) $=
    ( v.f_p wapp1 tlam wfiff tlam-p1 wex-p1 wcls wb wa ax-12.1 v.g_p wi wap-p1 v.i v.m wap
    t2_08 fiff-at cv-refl cv-bapp0 cv-iff cv-imp cv-mp qsyl t4_21 qiffMp cv-sym ded-fiff v.v
    wall df-fiff cv-trans cv-all0 q20_11 qcomp cv-red1 cv-ball10 bt-iff1 cv-bvac1 cv-bapp1 v.u
    v.x_p wn wall-p1 df-cls v.w_p df-ex-p1 bt-and1 cv-bap1 cv-and bt-iff0 cv-cbv0 cv-neg
    cv-all1 cv-bneg1 cv-cbv1 cv-ball11 q10_11_28-p1 ax-mp )
    DAFGAHZIZFJZKACGAHZDIZDELZBCGBHZELZMZNCJZKAFDOPWGWNDAPGAHZIZWODIZWJBPGBHZELZMZNZQPWGRZPWNRZQWPWQ
    WTWPSPGSHZDIZQWPWQQWPTXDDWPTPGZTDUAZMZQWPTXDUAZXGMZQWPXGXFMZXHWPWPXKWPUBZWPXGTWOUAZMZQWPXKQTDWOU
    CWPWPXNXKWPUDZXGXGXMXFXGUDZATPUEUFUGUHUIXKXHXGXFUJUKUIWPWPXHXJXOXFXIXGXGXIXFSTPUEULXPUFUGUHUMWPW
    PXEWQXOXEUNXDUAZUNDUAZMZUNHUOZWQUNXDDUPXTUNWOUAZXRMZUNHUOZWQXSYBUNXQYAXRXRXQUNPGZYASUNPUEYAYDAUN
    PUEZULZUQXRUDZUFURWQYCUNWODUPZULUQUQUGUHWPWPWTXLDWRIZWTQWPWTQDWREUSYIWPWTWTYIXRUNWRUAZMZUNHUOZWP
    UNDWRUPYLXRYAMZUNHUOZWPYKYMUNXRXRYJYAYGYJYDYABUNPUEZYFUQUFURWPYNUNDWOUPZULUQUQWTUDUGUHUIUTWPXBXA
    XCWPXRYDMZUNHUOZXBWPYNYRYPYMYQUNXRXRYAYDYGYEUFURUQXBYRXBPXRUNWEUAZMZUNHUOZFJRZYRWFUUAFPUNDWEUPVA
    UUBPYTFJRZUNHUOYRYTUNFPVBUUCYQUNUUCPXRFJRZPYSFJRZMYQXRYSFPVCUUDXRUUEYDXRFPVDUUEPUNFGZFJRYDYSUUFF
    PAUNFUEVAUNFPVEUQUFUQURUQUQULUQXAYDXRMZUNHUOZWJVFVGGZVFPGZMZVFHUOZVGERZNZVHZVGJZVIZVHZMZNZXCWQUU
    HWTUUSWQYCUUHYHYBUUGUNYAYDXRXRYEYGUFURUQWJWJWSUURWJUDWSUUIVFHZWRIZUUMNVGJZKZUURVFVGWREVJUVDVKUVC
    RZVHZVKJVIZVHUURVKUVCVLUVGUUQUVGVFVKGZUUJMZVFHZUOZVKERZNZVHZVKJVIZUUQUVFUVNVKUVEUVMUVEUNVKGZYJMZ
    UNHUOZUVLNZUVMUVEVKUVBVGJRZVKUUMVGJRZNUVSUVBUUMVGVKVMUVTUVRUWAUVLUVTVKUNUVAUAZYJMZUNHUOZVGJRZUVR
    UVBUWDVGVKUNUVAWRUPVAUWEVKUWCVGJRZUNHUOUVRUWCUNVGVKVBUWFUVQUNUWFVKUWBVGJRZVKYJVGJRZMUVQUWBYJVGVK
    VCUWGUVPUWHYJUWGVKUNVGGZVGJRUVPUWBUWIVGVKVFUNVGUEVAUNVGVKVEUQYJVGVKVDUFUQURUQUQVGVKEVNZVOUQUVRUV
    KUVLUVLUVRUVPYDMZUNHUOZUVKUVQUWKUNUVPUVPYJYDUVPUDYOUFURUVKUWLUVIUWKVFUNUNUVJUAUNUVHVFHUAZUNUUJVF
    HUAZMUWKUVHUUJVFUNVPUWMUVPUWNYDVFUNVKUEVFUNPUEUFUQVQULUQUVLUDVOUQVRVSUUQUVOUUOUVNVGVKVKUUPRVKUUN
    VGJRZVHUVNUUNVGVKVTUWOUVMUWOVKUULVGJRZUWANUVMUULUUMVGVKVMUWPUVKUWAUVLUWPVKUUKVGJRZVFHUOUVKUUKVFV
    GVKVBUWQUVIVFUWQVKUUIVGJRZVKUUJVGJRZMUVIUUIUUJVGVKVCUWRUVHUWSUUJVFVGVKVEUUJVGVKVDUFUQURUQUWJVOUQ
    VRUQWAULUQVRUQUQUFVOXCUUTXCPWICJRZPWMCJRZNUUTWIWMCPVMUWTUUHUXAUUSUWTPUNWHUAZXRMZUNHUOZCJRZUUHWIU
    XDCPUNWHDUPVAUXEPUXCCJRZUNHUOUUHUXCUNCPVBUXFUUGUNUXFPUXBCJRZPXRCJRZMUUGUXBXRCPVCUXGYDUXHXRUXGPUN
    CGZCJRYDUXBUXICPAUNCUEVAUNCPVEUQXRCPVDUFUQURUQUQUXAPWJCJRZPWLCJRZMUUSWJWLCPVCUXJWJUXKUURWJCPVDUX
    KPUVPUNHZWKIZUVLNVKJZKZCJRZUURWLUXOCPUNVKWKEVJVAUXPPVGUXNRZVHZVGJVIZVHZCJRZUURUXOUXTCPVGUXNVLVAU
    YAPUXSCJRZVHUURUXSCPVTUYBUUQUYBPUXRCJRZVGJVIUUQUXRCPVGWBUYCUUOVGUYCPUXQCJRZVHUUOUXQCPVTUYDUUNUYD
    PUUIVFWKUAZMZVFHUOZUUMNZCJRZUUNUXQUYHCPUXQVGUXMVKJRZVGUVLVKJRZNUYHUXMUVLVKVGVMUYJUYGUYKUUMUYJVGV
    FUXLUAZUYEMZVFHUOZVKJRZUYGUXMUYNVKVGVFUXLWKUPVAUYOVGUYMVKJRZVFHUOUYGUYMVFVKVGVBUYPUYFVFUYPVGUYLV
    KJRZVGUYEVKJRZMUYFUYLUYEVKVGVCUYQUUIUYRUYEUYQVGUVHVKJRUUIUYLUVHVKVGUNVFVKUEVAVFVKVGVEUQUYEVKVGVD
    UFUQURUQUQVKVGEVNVOUQVAUYIPUYGCJRZPUUMCJRZNUUNUYGUUMCPVMUYSUULUYTUUMUYSPUYFCJRZVFHUOUULUYFVFCPVB
    VUAUUKVFVUAPUUICJRZPUYECJRZMUUKUUIUYECPVCVUBUUIVUCUUJUUICPVDVUCPVFCGZCJRUUJUYEVUDCPBVFCUEVAVFCPV
    EUQUFUQURUQUUMCPVDVOUQUQVRUQVSUQVRUQUQUQUFUQVOUQULUQUGUHWCWD $.
$}

$( mem-imp: half of *20.3: x e. z^(ps z) . -> . ps x. $)
${
  $d g! ph! $.
  $d g! ps $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps u $.
  $d ps v $.
  $d ps w! $.
  $d ps x! $.
  $d u v $.
  $d u w! $.
  $d u x $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d w! x $.
  $d w! x! $.
  $d x x! $.
  mem-imp $p |- ( ( cls ( \ ph! . ( x e. ph! ) ) ps ) -> ( ps x ) ) $=
    ( wap wmem tlam-p1 wcls v.g_p v.w_p wapp1 tlam wfiff wa wi wex-p1 t2_08 cv-refl v.v wap-p1
    df-cls v.x_p wn wall-p1 df-ex-p1 v.u wb wall df-fiff cv-bapp0 cv-sym cv-trans cv-iff
    cv-all0 df-mem cv-red1 cv-bapp1 cv-and cv-neg cv-all1 cv-imp cv-mp t3_27 t3_26 qsyl fiff-at
    cv-beta0 ded-iff bt-and1 cv-ball10 bt-iff1 cv-bvac1 ded-ex-p1 )
    ACDZCABEZBFZGZHAIJZAKZCLZAIEZMZIFZVPVPNVPWBOZNVPPVPVPVPWCVPQZVPRIJZRKZCLZIVOSZMZIFZOZWCRICVOTWKU
    AWJSZUBZUAFUCZUBZWCUAWJUDWOUAWBSZUBZUAFUCZUBZWCWNWRWMWQUAWLWPWIWAIUAWGVSWHVTWGUEWFDZUECDZUFZUEKU
    GZVSUEWFCUHXCUEVRDZXAUFZUEKUGZVSXBXEUEWTXDXAXAWTUEIJZXDRUEIUIXDXGAUEIUIUJUKXAQULUMVSXFUEVRCUHUJU
    KUKWHVQVTWHIABJZBFSVQVNXHBIABUNUOABIUPUKVTVQAIUNZUJUKUQUOURUSURWCWSUAWBUDUJUKUKUKUTVAVPAHJZAKZCL
    ZAHEZMZMZVMNVPHWBSZMZVMNXJVMXOXOXLXJVMUFZXOXNXLVPXNVBZXLXMVCVDXLAXKDZVMUFZNXLXRNAXKCVEXLXLYAXRXL
    QXTXJVMVMXJAVFVMQZULUTVAVDXOXMNXOXJNXOXNXMXSXLXMVBVDXOXOXMXJXOQAHUNZUTVAVGXOXQVMVMVPVPXNXPWDXNRH
    JZRCDZUFZRKUGZXJMZXPXLYGXMXJXLRXKDZYEUFZRKUGYGRXKCUHYJYFRYIYDYEYEARHUIYEQULUMUKYCUQXPYHXPHVSIFSZ
    HVTIFSZMYHVSVTIHVHYKYGYLXJYKHRVRDZYEUFZRKUGZIFSZYGVSYOIHRVRCUHUOYPHYNIFSZRKUGYGYNRIHVIYQYFRYQHYM
    IFSZHYEIFSZUFYFYMYEIHVJYRYDYSYEYRHWEIFSYDYMWEIHARIUIUORIHUPUKYEIHVKULUKUMUKUKYLHVQIFSXJVTVQIHXIU
    OAIHUPUKUQUKUJUKUQYBUTVAVL $.
$}

$( mem-pred: *20.3 at a predicative function. $)
${
  $d g! ph! $.
  $d g! ps! $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! z $.
  $d i m $.
  $d i v $.
  $d m ps! $.
  $d m x $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps! u $.
  $d ps! v $.
  $d ps! w! $.
  $d ps! x! $.
  $d u v $.
  $d u w! $.
  $d u x! $.
  $d u z $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v z $.
  $d w! x $.
  $d w! x! $.
  $d w! z $.
  $d x x! $.
  $d x! z $.
  mem-pred $p |- ( ( cls ( \ ph! . ( x e. ph! ) ) ( \ z . ( ps! z ) ) ) <-> ( ps! x ) ) $=
    ( wapp1 tlam wmem tlam-p1 wcls t2_08 wap wi mem-imp cv-refl cv-bapp0 cv-imp cv-mp qsyl
    v.w_p wfiff wa wex-p1 v.i v.m wb t3_27 t3_3 ax-mp ded-iffi cv-sym cv-iff ded-fiff df-mem
    qcomp v.v wall df-fiff cv-trans cv-all0 cv-and wap-p1 some-p1 bt-and1 cv-red1 cv-ball10
    bt-iff1 cv-bapp1 cv-bvac1 v.x_p wn wall-p1 df-ex-p1 v.u v.g_p cv-bneg1 cv-neg cv-cbv1
    bt-iff0 cv-red0 cv-cbv0 cv-all1 df-cls qiffI )
    BDEBFZACGZCHZIZADEZWGWGWHWGJWGAWDKZLWGWHLACWDMWGWGWIWHWGNBADOPQRWHASEZAFZWDTZASGZUASHZUBZLWHWGLW
    HWHAFZWDTZADGZUAZWOWHUCDEUCFZWTTZWRUAZLWHWSLWHXAWRWHUDWTWTWHUDDEZXCUEZLWHUDWTKZXEUEZLXCXCWHWHXCU
    AXCLWHXCXCLLWHXCUFWHXCXCUGUHZXGUIWHWHXDXFWHNZXCXEXCXEXEXCUCUDDOUJZXIUKPQULWHWHLWHWRLWHJWHWHWHWRX
    HWRWHADUMUJZPQUNWHWHXBWSXHXAWQWRWRXAUOWTKZXKUEZUOFUPZWQUOWTWTUQXMUOWPKZUOWDKZUEZUOFUPZWQXLXPUOXK
    XNXKXOXKUODEZXNUCUODOZXNXRAUODOUJZURXKXRXOXSXOXRBUODOZUJURUKUSWQXQUOWPWDUQUJZURURWRNUTPQDWNVAZWO
    LWSWOLDWNVBYCWSWOWOYCXRXOUEZUOFUPZWHUAZWSYCDWLSHZVAZDWMSHZVAZUAYFWLWMSDVCYHYEYJWHYHDUOWKKZXOUEZU
    OFUPZSHZVAZYEWLYMSDUOWKWDUQZVDYODYLSHZVAZUOFUPYEYLUOSDVEYRYDUOYRDYKSHZVAZDXOSHZVAZUEYDYKXOSDVFYT
    XRUUBXOYTDUOSEZSHZVAXRYKUUCSDAUOSOZVDUOSDVGURXOSDVHUKURUSURURYJDWJSHZVAWHWMWJSDASUMZVDASDVGURUTU
    RYEWQWHWRYEXQWQYDXPUOXRXNXOXOXTXONUKUSYBURXJUTURWONPQRWHWHWOWGXHWOVIWNVAZVJZVIHZVKZVJZWGVIWNVLUU
    LUOVIEZUOFZWDTZVIWFVAZUAVIHZUBZWGUULSUUQVAZVJZSHZVKZVJZUURUUKUVBUUKVMVNEZVMWDKZUEZVMFZUPZAVNEZUA
    ZVJZVNHVKZUVBUUKUOVNEZXOUEZUOFUPZUVIUAZVJZVNHVKUVLUUIUVQVIVNVNUUJVAVNUUHVIHVAZVJUVQUUHVIVNVOUVRU
    VPUVRVNUUMXOUEZUOFUPZAVIEZUAZVIHVAZUVPUUHUWBVIVNUUHVIYGVAZVIYIVAZUAUWBWLWMSVIVCUWDUVTUWEUWAUWDVI
    YNVAZUVTWLYMSVIYPVDUWFVIYQVAZUOFUPUVTYLUOSVIVEUWGUVSUOUWGVIYSVAZVIUUAVAZUEUVSYKXOSVIVFUWHUUMUWIX
    OUWHVIUUDVAUUMYKUUCSVIUUEVDUOSVIVGURXOSVIVHUKURUSURURUWEVIUUFVAUWAWMWJSVIUUGVDASVIVGURUTURVDUWCV
    NUVTVIHVAZVNUWAVIHZVAZUAUVPUVTUWAVIVNVCUWJUVOUWLUVIUWJVNUVSVIHVAZUOFUPUVOUVSUOVIVNVEUWMUVNUOUWMV
    NUUMVIHVAZVNXOVIHVAZUEUVNUUMXOVIVNVFUWNUVMUWOXOUOVIVNVGXOVIVNVHUKURUSURAVIVNVGUTURURVPURVQUVQUVK
    VNUVPUVJUVOUVHUVIUVIUVOUVMXRUEZUOFUPZUVHUVNUWPUOUVMUVMXOXRUVMNYAUKUSUVHUWQUVFUWPVMUOUOUVGKUOUVDV
    MFKZUOUVEVMFKZUEUWPUVDUVEVMUOVRUWRUVMUWSXRVMUOVNOUWSUOVMDEZVMFKXRUVEUWTVMUOBVMDOVSVMUODOURUKURVT
    UJURUVINUTVPWAURUVBUVLUUTUVKSVNVNUVAVAVNUUSSHVAZVJUVKUUSSVNVOUXAUVJUXAVNVMSEZUVEUEZVMFUPZWJUAZSH
    VAZUVJUUSUXESVNUUSSUUOVIHVAZSUUPVIHVAZUAUXEUUOUUPVISVCUXGUXDUXHWJUXGSVMUUNKZUVEUEZVMFUPZVIHVAZUX
    DUUOUXKVISVMUUNWDUQVDUXLSUXJVIHVAZVMFUPUXDUXJVMVISVEUXMUXCVMUXMSUXIVIHVAZSUVEVIHVAZUEUXCUXIUVEVI
    SVFUXNUXBUXOUVEUXNSVMVIEZVIHVAUXBUXIUXPVISUOVMVIOVDVMVISVGURUVEVISVHUKURUSURURUXHSUWKVAWJUUPUWAV
    ISUUPVIACEZCHVAUWAWEUXQCVIACUMVDACVIVGURVDAVISVGURUTURVDUXFVNUXDSHVAZVNUUFVAZUAUVJUXDWJSVNVCUXRU
    VHUXSUVIUXRVNUXCSHVAZVMFUPUVHUXCVMSVNVEUXTUVFVMUXTVNUXBSHVAZVNUVESHVAZUEUVFUXBUVESVNVFUYAUVDUYBU
    VEVMSVNVGUVESVNVHUKURUSURASVNVGUTURURVPURVQUJURVPUURUVCSUUQVLUJURWGUURUOVIWDWFWBUJURURPQWC $.
$}

$( q20_3: PM *20.3, Vol. I (1910) p. 203: |- : x e. z^(ps z) . <-> . ps x. $)
${
  $d f! g! $.
  $d f! ps $.
  $d f! u $.
  $d f! v $.
  $d f! x! $.
  $d g! m $.
  $d g! ph! $.
  $d g! ps $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d i m $.
  $d i v $.
  $d m ps $.
  $d m x $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps u $.
  $d ps v $.
  $d ps w! $.
  $d ps x! $.
  $d u v $.
  $d u w! $.
  $d u x $.
  $d u x! $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d w! x $.
  $d w! x! $.
  $d x x! $.
  q20_3 $p |- ( ( cls ( \ ph! . ( x e. ph! ) ) ps ) <-> ( ps x ) ) $=
    ( wmem tlam-p1 wcls wap t2_08 mem-imp qsyl v.g_p v.f_p wapp1 tlam wfiff wex-p1 v.v ax-12.1
    v.x_p wap-p1 wn wall-p1 df-ex-p1 v.u wb wall df-fiff cv-refl cv-bapp0 cv-sym cv-trans
    cv-iff cv-all0 cv-red1 cv-neg cv-all1 cv-mp ded-a wa v.w_p wi v.i v.m t3_27 fiff-at cv-imp
    t4_21 qiffMp ded-fiff cv-beta0 t3_26 ded-iff df-mem qcomp cv-and some-p1 bt-and1 cv-ball10
    bt-iff1 cv-bapp1 cv-bvac1 cv-bneg1 cv-cbv1 bt-iff0 cv-bap0 cv-cbv0 df-cls ded-ex-p1 qiffI )
    CABDZBEZFZACGZWLWLWMWLHABCIJWLWMKCALMANZOZLEZWPPZWMCQLMZQNZOZLEZPZWQQLCRXBSXATZUAZSEUBZUAZWQSXAU
    CXFSWPTZUAZSEUBZUAZWQXEXIXDXHSXCXGWTWOLSWTUDCGZUDWSGZUEZUDNUFZWOUDCWSUGXNXKUDWNGZUEZUDNUFZWOXMXP
    UDXKXKXLXOXKUHXLUDLMZXOQUDLUIXOXRAUDLUIUJUKULUMWOXQUDCWNUGUJUKUKUNUOUPUOWQXJSWPUCUJUKUKUQURWMCAK
    MZANZOZUSZAUTMZANZCOZAUTDZUSUTEZPZVAWMKWPTZUSZWLVAYBXTCOZAKDZUSZYHYBVBKMVBNZCOZYLUSZVAYBYMVAYBYO
    YLYBVCYNCYBVCKMZVCCGZUEZVAYBVCYNGZYRUEZVAYBYRYQUEZYSYBYAUUBWMYAVDZYAYRVCXTGZUEZVAYAUUBVAVCCXTVEY
    AYAUUEUUBYAUHZYRYRUUDYQYRUHZAVCKUIULVFUQJUUBYSYRYQVGVHJYBYBYSUUAYBUHZYQYTYRYRYTYQVBVCKUIUJUUGULV
    FUQVIYBXSVAYBYLVAWMXSYBYBYAWMXSUEZUUCYAWMAXTGZUEZVAYAUUIVAACXTVEYAYAUUKUUIUUFWMWMUUJXSWMUHZXSAVJ
    ULVFUQJYBWMWMWMYAVKWMHJVLYBYBXSYLUUHYLXSAKVMUJZVFUQVNYBYBYPYMUUHYOYKYLYLYOQYNGZQCGZUEZQNUFZYKQYN
    CUGUUQQXTGZUUOUEZQNUFZYKUUPUUSQUUNUURUUOUUOUUNQKMZUURVBQKUIUURUVAAQKUIZUJZUKUUOUHZULUMYKUUTQXTCU
    GUJZUKUKYLUHVOVFUQKYGTZYHVAYMYHVAKYGVPUVFYMYHYHUVFUVAUUOUEZQNUFZXSUSZYMUVFKYEUTEZTZKYFUTEZTZUSUV
    IYEYFUTKVQUVKUVHUVMXSUVKKQYDGZUUOUEZQNUFZUTEZTZUVHYEUVPUTKQYDCUGZUNUVRKUVOUTEZTZQNUFUVHUVOQUTKVR
    UWAUVGQUWAKUVNUTEZTZKUUOUTEZTZUEUVGUVNUUOUTKVSUWCUVAUWEUUOUWCKQUTMZUTEZTUVAUVNUWFUTKAQUTUIZUNQUT
    KVTUKUUOUTKWAULUKUMUKUKUVMKYCUTEZTZXSYFYCUTKAUTVMZUNAUTKVTZUKVOUKUVHYKXSYLUVHUUTYKUVGUUSQUVAUURU
    UOUUOUVCUVDULUMUVEUKUUMVOUKYHUHVFUQJYBYJYHWLWMWMYAYIUULYAUUOUVAUEZQNUFZYIYAUUOUURUEZQNUFUWNQCXTU
    GUWOUWMQUUOUUOUURUVAUVDUVBULUMUKYIUWNYIKUUOQWNGZUEZQNUFZLETZUWNWOUWRLKQCWNUGUNUWSKUWQLETZQNUFUWN
    UWQQLKVRUWTUWMQUWTKUUOLETZKUWPLETZUEUWMUUOUWPLKVSUXAUUOUXBUVAUUOLKWAUXBKWRLETUVAUWPWRLKAQLUIUNQL
    KVTUKULUKUMUKUKUJUKVOYHSYGTZUAZSEZUBZUAZWLSYGUCUXGQSMZQNZCOZSWKTZUSSEZPZWLUXGUTUXLTZUAZUTEZUBZUA
    ZUXMUXFUXQUXFUDKMZXKUEZUDNZUFZXSUSZUAZKEUBZUXQUXFUVIUAZKEUBUYEUXDUYFSKKUXETKUXCSETZUAUYFUXCSKWBU
    YGUVIUYGKUXHUUOUEZQNUFZASMZUSZSETZUVIUXCUYKSKUXCSUVJTZSUVLTZUSUYKYEYFUTSVQUYMUYIUYNUYJUYMSUVQTZU
    YIYEUVPUTSUVSUNUYOSUVTTZQNUFUYIUVOQUTSVRUYPUYHQUYPSUWBTZSUWDTZUEUYHUVNUUOUTSVSUYQUXHUYRUUOUYQSUW
    GTUXHUVNUWFUTSUWHUNQUTSVTUKUUOUTSWAULUKUMUKUKUYNSUWITUYJYFYCUTSUWKUNAUTSVTUKVOUKUNUYLKUYISETZKUY
    JSEZTZUSUVIUYIUYJSKVQUYSUVHVUAXSUYSKUYHSETZQNUFUVHUYHQSKVRVUBUVGQVUBKUXHSETZKUUOSETZUEUVGUXHUUOS
    KVSVUCUVAVUDUUOQSKVTUUOSKWAULUKUMUKASKVTVOUKUKUOUKWCUYFUYDKUVIUYCUVHUYBXSXSUYBUVHUXTUVGUDQQUYAGQ
    UXSUDNGZQXKUDNGZUEUVGUXSXKUDQWDVUEUVAVUFUUOUDQKUIUDQCWEULUKWFUJXSUHVOUOUPUKUXQUYEUXOUYDUTKKUXPTK
    UXNUTETZUAUYDUXNUTKWBVUGUYCVUGKUDUTMZXKUEZUDNUFZYCUSZUTETZUYCUXNVUKUTKUXNUTUXJSETZUTUXKSETZUSVUK
    UXJUXKSUTVQVUMVUJVUNYCVUMUTUDUXIGZXKUEZUDNUFZSETZVUJUXJVUQSUTUDUXICUGUNVURUTVUPSETZUDNUFVUJVUPUD
    SUTVRVUSVUIUDVUSUTVUOSETZUTXKSETZUEVUIVUOXKSUTVSVUTVUHVVAXKVUTUTUDSMZSETVUHVUOVVBSUTQUDSUIUNUDSU
    TVTUKXKSUTWAULUKUMUKUKVUNUTUYTTYCUXKUYJSUTUXKSABMZBETUYJWJVVCBSABVMUNABSVTUKUNASUTVTUKVOUKUNVULK
    VUJUTETZUWJUSUYCVUJYCUTKVQVVDUYBUWJXSVVDKVUIUTETZUDNUFUYBVUIUDUTKVRVVEUXTUDVVEKVUHUTETZKXKUTETZU
    EUXTVUHXKUTKVSVVFUXSVVGXKUDUTKVTXKUTKWAULUKUMUKUWLVOUKUKUOUKWCUJUKUOUXMUXRUTUXLUCUJUKWLUXMQSCWKW
    GUJUKUKVFUQWHWI $.
$}

$( q20_34: PM *20.34, Vol. I (1910) p. 203: |- :. x = y . <-> : x e. alpha . ->_alpha . y e. alpha. An apparent variable alpha is an apparent variable ps!, with z^(ps!z) for alpha: *20.07. $)
${
  $d g! ph! $.
  $d g! ps! $.
  $d g! u $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! y $.
  $d g! z $.
  $d ph! ps! $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps! u $.
  $d ps! w! $.
  $d ps! x $.
  $d ps! x! $.
  $d ps! y $.
  $d u v $.
  $d u w! $.
  $d u x! $.
  $d u z $.
  $d v w! $.
  $d v x! $.
  $d v z $.
  $d w! x $.
  $d w! x! $.
  $d w! y $.
  $d w! z $.
  $d x x! $.
  $d x! y $.
  $d x! z $.
  q20_34 $p |- ( ( x = y ) <-> ( fimp ( \ ps! . ( cls ( \ ph! . ( x e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ( \ ps! . ( cls ( \ ph! . ( y e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) ) $=
    ( wident wapp1 tlam wmem tlam-p1 wcls wfimp-p1 v.w_p wi wall-p1 v.g_p wap-p1 wa wb mem-pred
    ded-a t3_26 t2_08 qsyl ident-at t3_27 ded-iff ded-mp ded-iffr t3_3 ax-mp cv-refl v.u v.x_p
    wall wn wfiff wex-p1 df-cls df-ex-p1 v.v wap bt-and1 df-fiff cv-red1 cv-ball10 bt-iff1
    cv-bapp0 cv-bapp1 cv-trans cv-bvac1 cv-iff cv-all0 df-mem cv-and bt-iff0 cv-cbv0 cv-sym
    cv-neg cv-all1 cv-bneg1 cv-cbv1 cv-imp bt-imp1 cv-ball11 cv-mp q10_11_21-p1 df-fimp-p1
    cv-red0 ax-10.1-p1 df-ident qiffI )
    ABFZCEGCHZADIZDJZKZEJZWNBDIZDJZKZEJZLZWMCMGCHZWPKZXDWTKZNZMJZOZNWMXCNWMPXHWMCPGCHZWPKZXJWTKZNZNZ
    WMPXHQZNWMXKRZXLNXNXLBPGZXPXLXQSZXPBCDPTZUAAPGZXQXPXPWMXTXQNZXPWMWMWMXKUBWMUCUDABPUEUDXKXTXPXKXT
    SZXPACDPTZUAWMXKUFUGUHUIWMXKXLUJUKWMWMXMXOWMULZXMUMUNGZUMPGZSZUMHUOZAUNGZRZUPZUNJZOZUPZYHBUNGZRZ
    UPZUNJZOZUPZNZXOXKYNXLYTXKYEUMHZXJUQZUNWPQZRUNJZURZYNUMUNXJWPUSZUUFMUUEQZUPZMJOZUPZYNMUUEUTZUUJY
    MUUJUMMGZYFSZUMHZUOZAMGZRZUPZMJOZYMUUIUUSMUUHUURUUHVAMGZVAXJVBZSZVAHZUOZUUQRZUURUUHMUUCUNJQZMUUD
    UNJZQZRUVFUUCUUDUNMVCUVGUVEUVIUUQUVGMVAUUBVBZUVBSZVAHUOZUNJQZUVEUUCUVLUNMVAUUBXJVDVEUVMMUVKUNJQZ
    VAHUOUVEUVKVAUNMVFUVNUVCVAUVNMUVJUNJZQZMUVBUNJQZSUVCUVJUVBUNMVGUVPUVAUVQUVBUVPMVAUNGZUNJZQUVAUVJ
    UVRUNMUMVAUNVHZVEVAUNMVIVJUVBUNMVKVLVJVMVJVJZUVIMYIUNJZQZUUQUUDYIUNMUUDUNADGZDJZQYIWOUWDDUNADVNZ
    VEADUNVIVJZVEAUNMVIZVJVOVJZUVEUUPUUQUUQUVEUVAVAPGZSZVAHUOZUUPUVCUWKVAUVAUVAUVBUWJUVAULCVAPVHZVLV
    MUUPUWLUUNUWKUMVAVAUUOVBVAUUMUMHVBZVAYFUMHVBZSUWKUUMYFUMVAVPUWNUVAUWOUWJUMVAMVHZUMVAPVHZVLVJVQVR
    VJZUUQULZVOVJVSVTYMUUTYKUUSUNMMYLQMYJUNJQZUPUUSYJUNMWAUWTUURUWTMYHUNJQZUWCRUURYHYIUNMVCUXAUUPUWC
    UUQUXAMYGUNJQZUMHUOUUPYGUMUNMVFUXBUUNUMUXBMYEUNJZQZMYFUNJQZSUUNYEYFUNMVGUXDUUMUXEYFUMUNMVIYFUNMV
    KVLVJVMVJZUWHVOVJVSVJWBZVRVJVSVJVJXLUUCUNWTQZRUNJZURZYTUMUNXJWTUSZUXJMUXIQZUPZMJOZUPZYTMUXIUTZUX
    NYSUXNUUPBMGZRZUPZMJOZYSUXMUXSMUXLUXRUXLUVEUXQRZUXRUXLUVGMUXHUNJZQZRUYAUUCUXHUNMVCUVGUVEUYCUXQUW
    AUYCMYOUNJZQZUXQUXHYOUNMUXHUNBDGZDJZQYOWSUYFDUNBDVNZVEBDUNVIVJZVEBUNMVIZVJVOVJZUVEUUPUXQUXQUWRUX
    QULZVOVJVSVTYSUXTYQUXSUNMMYRQMYPUNJQZUPUXSYPUNMWAUYMUXRUYMUXAUYERUXRYHYOUNMVCUXAUUPUYEUXQUXFUYJV
    OVJVSVJWBZVRVJVSVJVJWCXOUUAXOPXEMJQZPXFMJQZNUUAXEXFMPWDUYOYNUYPYTUYOPUWJVAHZXDUQZPWPQZRPJZURZMJQ
    ZYNXEVUAMPVAPXDWPUSVEVUBPUNUYTQZUPZUNJOZUPZMJQZYNVUAVUFMPUNUYTUTVEVUGPVUEMJQZUPYNVUEMPWAVUHYMVUH
    PVUDMJQZUNJOYMVUDMPUNWEVUIYKUNVUIPVUCMJQZUPYKVUCMPWAVUJYJVUJPYEUMXDVBZSZUMHUOZYIRZMJQZYJVUCVUNMP
    VUCUNUYRPJQZUNUYSPJQZRVUNUYRUYSPUNVCVUPVUMVUQYIVUPUNUMUYQVBZVUKSZUMHUOZPJQZVUMUYRVUTPUNUMUYQXDVD
    VEVVAUNVUSPJQZUMHUOVUMVUSUMPUNVFVVBVULUMVVBUNVURPJQZUNVUKPJQZSVULVURVUKPUNVGVVCYEVVDVUKVVCUNYFPJ
    QYEVURYFPUNVAUMPVHZVEUMPUNVIVJVUKPUNVKVLVJVMVJVJZVUQUNXTPJQYIUYSXTPUNUYSPUWEQXTWOUWDDPUWFVEADPVI
    VJVEAPUNVIVJVOVJVEVUOPVUMMJQZPYIMJQZRYJVUMYIMPVCVVGYHVVHYIVVGPVULMJQZUMHUOYHVULUMMPVFVVIYGUMVVIP
    YEMJQZPVUKMJQZSYGYEVUKMPVGVVJYEVVKYFYEMPVKVVKPUUMMJZQYFVUKUUMMPCUMMVHVEUMMPVIVJVLVJVMVJZYIMPVKVO
    VJVJVSVJVTVJVSVJVJVJUYPPUYRPWTQZRPJZURZMJQZYTXFVVPMPVAPXDWTUSVEVVQPUNVVOQZUPZUNJOZUPZMJQZYTVVPVW
    AMPUNVVOUTVEVWBPVVTMJQZUPYTVVTMPWAVWCYSVWCPVVSMJQZUNJOYSVVSMPUNWEVWDYQUNVWDPVVRMJQZUPYQVVRMPWAVW
    EYPVWEPVUMYORZMJQZYPVVRVWFMPVVRVUPUNVVNPJQZRVWFUYRVVNPUNVCVUPVUMVWHYOVVFVWHUNXQPJQYOVVNXQPUNVVNP
    UYGQXQWSUYFDPUYHVEBDPVIVJVEBPUNVIVJVOVJVEVWGVVGPYOMJQZRYPVUMYOMPVCVVGYHVWIYOVVMYOMPVKVOVJVJVSVJV
    TVJVSVJVJVJWCVJZVRVJWCWFWGWMWMXIXCYDXIMWRQZMXBQZNZMJOZXCXGVWMMXEVWKXFVWLXEYEUUMSZUMHUOZYIRZUPZUN
    JZOZUPZVWKXEUUBXDUQZUUDRUNJZURZVXAUMUNXDWPUSZVXDPVXCQZUPZPJOZUPZVXAPVXCUTZVXHVWTVXHYFUUMSZUMHZUO
    ZXTRZUPZPJOZVWTVXGVXOPVXFVXNVXFUWJVAXDVBZSZVAHZUOZXTRZVXNVXFPVXBUNJQZPUVHQZRVYAVXBUUDUNPVCVYBVXT
    VYCXTVYBPUVJVXQSZVAHUOZUNJQZVXTVXBVYEUNPVAUUBXDVDVEVYFPVYDUNJQZVAHUOVXTVYDVAUNPVFVYGVXRVAVYGPUVO
    QZPVXQUNJQZSVXRUVJVXQUNPVGVYHUWJVYIVXQVYHPUVSQUWJUVJUVRUNPUVTVEVAUNPVIVJVXQUNPVKVLVJVMVJVJZVYCPU
    WBQZXTUUDYIUNPUWGVEAUNPVIZVJVOVJZVXTVXMXTXTVXTUWJUVASZVAHUOZVXMVXRVYNVAUWJUWJVXQUVAUWJULCVAMVHZV
    LVMVXMVYOVXKVYNUMVAVAVXLVBUWOUWNSVYNYFUUMUMVAVPUWOUWJUWNUVAUWQUWPVLVJVQVRVJZXTULZVOVJVSVTVWTVXPV
    WRVXOUNPPVWSQPVWQUNJQZUPVXOVWQUNPWAVYSVXNVYSPVWPUNJQZVYKRVXNVWPYIUNPVCVYTVXMVYKXTVYTPVWOUNJQZUMH
    UOVXMVWOUMUNPVFWUAVXKUMWUAPUXCQZPUUMUNJQZSVXKYEUUMUNPVGWUBYFWUCUUMUMUNPVIUUMUNPVKVLVJVMVJZVYLVOV
    JVSVJWBZVRVJVSVJVJVWKVXAVWKMUVAVAHZWNUQZMWPQZRMJZURZEJQZVXAWQWUJEMVAMWNWPUSVEWUKMUNWUIQZUPZUNJOZ
    UPZEJQZVXAWUJWUOEMUNWUIUTVEWUPMWUNEJQZUPVXAWUNEMWAWUQVWTWUQMWUMEJQZUNJOVWTWUMEMUNWEWURVWRUNWURMW
    ULEJQZUPVWRWULEMWAWUSVWQWUSMYEUMWNVBZSZUMHUOZYIRZEJQZVWQWULWVCEMWULUNWUGMJQZUNWUHMJQZRWVCWUGWUHM
    UNVCWVEWVBWVFYIWVEUNUMWUFVBZWUTSZUMHUOZMJQZWVBWUGWVIMUNUMWUFWNVDVEWVJUNWVHMJQZUMHUOWVBWVHUMMUNVF
    WVKWVAUMWVKUNWVGMJQZUNWUTMJQZSWVAWVGWUTMUNVGWVLYEWVMWUTWVLUNVVLQYEWVGUUMMUNVAUMMVHZVEUMMUNVIVJWU
    TMUNVKVLVJVMVJVJZWVFUNUUQMJZQYIWUHUUQMUNWUHMUWEQUUQWOUWDDMUWFVEADMVIVJVEAMUNVIVJVOVJVEWVDMWVBEJQ
    ZMYIEJQZRVWQWVBYIEMVCWVQVWPWVRYIWVQMWVAEJQZUMHUOVWPWVAUMEMVFWVSVWOUMWVSMYEEJQZMWUTEJQZSVWOYEWUTE
    MVGWVTYEWWAUUMYEEMVKWWAMUMEGZEJQUUMWUTWWBEMCUMEVHVEUMEMVIVJVLVJVMVJZYIEMVKVOVJVJVSVJVTVJVSVJVJVJ
    ZVRVJXFVWPYORZUPZUNJZOZUPZVWLXFVXBUXHRUNJZURZWWIUMUNXDWTUSZWWKPWWJQZUPZPJOZUPZWWIPWWJUTZWWOWWHWW
    OVXMXQRZUPZPJOZWWHWWNWWSPWWMWWRWWMVXTXQRZWWRWWMVYBPUYBQZRWXAVXBUXHUNPVCVYBVXTWXBXQVYJWXBPUYDQZXQ
    UXHYOUNPUYIVEBUNPVIZVJVOVJZVXTVXMXQXQVYQXQULZVOVJVSVTWWHWWTWWFWWSUNPPWWGQPWWEUNJQZUPWWSWWEUNPWAW
    XGWWRWXGVYTWXCRWWRVWPYOUNPVCVYTVXMWXCXQWUDWXDVOVJVSVJWBZVRVJVSVJVJVWLWWIVWLMWUGMWTQZRMJZURZEJQZW
    WIXAWXKEMVAMWNWTUSVEWXLMUNWXJQZUPZUNJOZUPZEJQZWWIWXKWXPEMUNWXJUTVEWXQMWXOEJQZUPWWIWXOEMWAWXRWWHW
    XRMWXNEJQZUNJOWWHWXNEMUNWEWXSWWFUNWXSMWXMEJQZUPWWFWXMEMWAWXTWWEWXTMWVBYORZEJQZWWEWXMWYAEMWXMWVEU
    NWXIMJQZRWYAWUGWXIMUNVCWVEWVBWYCYOWVOWYCUNUXQMJZQYOWXIUXQMUNWXIMUYGQUXQWSUYFDMUYHVEBDMVIVJVEBMUN
    VIVJVOVJVEWYBWVQMYOEJQZRWWEWVBYOEMVCWVQVWPWYEYOWWCYOEMVKVOVJVJVSVJVTVJVSVJVJVJZVRVJWCVTXCVWNMWRX
    BWHZVRVJWCWFXCUUQUXQNMJZOZNXCWMNXCPWYHXCYANZXCPWYHQZNXCXTRZXQNWYJXLXQWYLXRWYLXSUAXKXLWYLWYLXIXMW
    YLXCNWYLXINWYLXCXCXCXTUBXCUCUDWYLWYLXCXIWYLULXCVWNXIWYGVWMXGMVWKXEVWLXFVWKVXAXEWWDVXAVXDXEVXAVXI
    VXDVWTVXHVWTVXPVXHWUEVXOVXGPVXNVXFVXNVYAVXFVXMVXTXTXTVXTVXMVXRVXKVAUMUMVXSVBVURUMVXQVAHVBZSVXKUW
    JVXQVAUMVPVURYFWYMUUMVVEWYMWVGUUMVXQUVAVAUMVYPWIWVNVJVLVJVQVRZVYRVOVXFVYAVYMVRVJVSVTVJVSVXDVXIVX
    JVRVJXEVXDVXEVRVJVJVWLWWIXFWYFWWIWWKXFWWIWWPWWKWWHWWOWWHWWTWWOWXHWWSWWNPWWRWWMWWRWXAWWMVXMVXTXQX
    QWYNWXFVOWWMWXAWXEVRVJVSVTVJVSWWKWWPWWQVRVJXFWWKWWLVRVJVJWCVTVJWCWFXIXONXIXMNPXHWJXIXIXOXMXIULXO
    UUAXMVWJYNXKYTXLYNUUFXKYNUUKUUFYMUUJYMUUTUUJUXGUUSUUIMUURUUHUURUVFUUHUUPUVEUUQUUQUVEUUPUVCUUNVAU
    MUMUVDVBWVGUMUVBVAHVBZSUUNUVAUVBVAUMVPWVGUUMWYOYFWVNWYOVURYFUVBUWJVAUMUWMWIVVEVJVLVJVQVRZUWSVOUU
    HUVFUWIVRVJVSVTVJVSUUFUUKUULVRVJXKUUFUUGVRVJYTUXJXLYTUXOUXJYSUXNYSUXTUXNUYNUXSUXMMUXRUXLUXRUYAUX
    LUUPUVEUXQUXQWYPUYLVOUXLUYAUYKVRVJVSVTVJVSUXJUXOUXPVRVJXLUXJUXKVRVJWCVJWCWFUDXKXTWYLYBWYLYCUAXCX
    TUFUIUHUGXCXTXQUJUKXCXCYAWYKXCULZWYKYAWYKPWVPQZPWYDQZNYAUUQUXQMPWDWYRXTWYSXQAMPVIBMPVIWCVJVRWCWF
    WGXCXCWYIWMWYQWMWYIABMWKVRWCWFWL $.
$}

$( q20_35: PM *20.35, Vol. I (1910) p. 204: |- :. x = y . <-> : x e. alpha . <->_alpha . y e. alpha. An apparent variable alpha is an apparent variable ps!, with z^(ps!z) for alpha: *20.07. $)
${
  $d g! ph! $.
  $d g! ps! $.
  $d g! u $.
  $d g! v $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! y $.
  $d g! z $.
  $d ph! ps! $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps! u $.
  $d ps! w! $.
  $d ps! x $.
  $d ps! x! $.
  $d ps! y $.
  $d u v $.
  $d u w! $.
  $d u x! $.
  $d u z $.
  $d v w! $.
  $d v x! $.
  $d v z $.
  $d w! x $.
  $d w! x! $.
  $d w! y $.
  $d w! z $.
  $d x x! $.
  $d x! y $.
  $d x! z $.
  q20_35 $p |- ( ( x = y ) <-> ( fiff ( \ ps! . ( cls ( \ ph! . ( x e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ( \ ps! . ( cls ( \ ph! . ( y e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) ) $=
    ( wident wapp1 tlam wmem tlam-p1 wcls wfiff-p1 v.w_p wb wall-p1 wi v.g_p wap-p1 wa mem-pred
    ded-a q13_11 t2_08 ded-iff cv-refl df-fiff-p1 cv-bapp1 cv-iff cv-all1 cv-trans cv-imp cv-mp
    ax-10.1-p1 bt-iff1 qsyl qcomp t4_22 t4_21 qiffMp v.u v.x_p wall wn wfiff wex-p1 df-cls
    df-ex-p1 v.v wap bt-and1 df-fiff cv-red1 cv-ball10 cv-bapp0 cv-bvac1 cv-all0 df-mem cv-and
    bt-iff0 cv-cbv0 cv-sym cv-neg cv-bneg1 cv-cbv1 cv-ball11 q10_11_21-p1 cv-red0 ded-iffr
    qiffI )
    ABFZCEGCHZADIZDJZKZEJZWKBDIZDJZKZEJZLZWJCMGCHZWMKZXAWQKZNZMJZOZPWJWTPWJQXEWJCQGCHZWMKZXGWQKZNZPW
    JQXERZPWJXHBQGZNZXLXINZSXJWJXMXNWJXHAQGZNZXOXLNZSXMWJXPXQXPWJACDQTZUAWJAMGZBMGZNZMJZOZXQWJADGZDJ
    ZBDGZDJZLZPWJYCPWJYHWJWJYHNZWJABDUBZUAWJUCUDWJWJYHYCWJUEZYHMYERZMYGRZNZMJOZYCMYEYGUFZYNYAMYLXSYM
    XTADMUGZBDMUGZUHUIUJUKULYCQYBRZPYCXQPQYBUMYCYCYSXQYCUEYSQXSMJZRZQXTMJZRZNXQXSXTMQUNUUAXOUUCXLAMQ
    UGBMQUGUHUJZUKULUOUPXHXOXLUQUOWJXIXLNZXNUUEWJBCDQTZUAUUEXNXIXLURUSUOUPXHXLXIUQUOWJWJXJXKYKXJUTVA
    GZUTQGZNZUTHVBZAVAGZSZVCZVAJZOZVCZUUJBVAGZSZVCZVAJZOZVCZNZXKXHUUPXIUVBXHUUGUTHZXGVDZVAWMRZSVAJZV
    EZUUPUTVAXGWMVFZUVHMUVGRZVCZMJOZVCZUUPMUVGVGZUVLUUOUVLUTMGZUUHNZUTHZVBZXSSZVCZMJOZUUOUVKUVTMUVJU
    VSUVJVHMGZVHXGVIZNZVHHZVBZXSSZUVSUVJMUVEVAJRZMUVFVAJZRZSUWGUVEUVFVAMVJUWHUWFUWJXSUWHMVHUVDVIZUWC
    NZVHHVBZVAJRZUWFUVEUWMVAMVHUVDXGVKVLUWNMUWLVAJRZVHHVBUWFUWLVHVAMVMUWOUWDVHUWOMUWKVAJZRZMUWCVAJRZ
    NUWDUWKUWCVAMUNUWQUWBUWRUWCUWQMVHVAGZVAJZRUWBUWKUWSVAMUTVHVAVNZVLVHVAMUGUJUWCVAMVOUHUJVPUJUJZUWJ
    MUUKVAJZRZXSUVFUUKVAMUVFVAYERUUKWLYDDVAADVQZVLADVAUGUJZVLAVAMUGZUJVRUJZUWFUVRXSXSUWFUWBVHQGZNZVH
    HVBZUVRUWDUXJVHUWBUWBUWCUXIUWBUECVHQVNZUHVPUVRUXKUVPUXJUTVHVHUVQVIVHUVOUTHVIZVHUUHUTHVIZNUXJUVOU
    UHUTVHVSUXMUWBUXNUXIUTVHMVNZUTVHQVNZUHUJVTWAUJZXSUEZVRUJWBUIUUOUWAUUMUVTVAMMUUNRMUULVAJRZVCUVTUU
    LVAMWCUXSUVSUXSMUUJVAJRZUXDSUVSUUJUUKVAMVJUXTUVRUXDXSUXTMUUIVAJRZUTHVBUVRUUIUTVAMVMUYAUVPUTUYAMU
    UGVAJZRZMUUHVAJRZNUVPUUGUUHVAMUNUYCUVOUYDUUHUTVAMUGUUHVAMVOUHUJVPUJZUXGVRUJWBUJWDZWAUJWBUJUJXIUV
    EVAWQRZSVAJZVEZUVBUTVAXGWQVFZUYIMUYHRZVCZMJOZVCZUVBMUYHVGZUYMUVAUYMUVRXTSZVCZMJOZUVAUYLUYQMUYKUY
    PUYKUWFXTSZUYPUYKUWHMUYGVAJZRZSUYSUVEUYGVAMVJUWHUWFVUAXTUXBVUAMUUQVAJZRZXTUYGUUQVAMUYGVAYGRUUQWP
    YFDVABDVQZVLBDVAUGUJZVLBVAMUGZUJVRUJZUWFUVRXTXTUXQXTUEZVRUJWBUIUVAUYRUUSUYQVAMMUUTRMUURVAJRZVCUY
    QUURVAMWCVUIUYPVUIUXTVUCSUYPUUJUUQVAMVJUXTUVRVUCXTUYEVUFVRUJWBUJWDZWAUJWBUJUJUHXKUVCXKQXBMJRZQXC
    MJRZNUVCXBXCMQUNVUKUUPVULUVBVUKQUXIVHHZXAVDZQWMRZSQJZVEZMJRZUUPXBVUQMQVHQXAWMVFVLVURQVAVUPRZVCZV
    AJOZVCZMJRZUUPVUQVVBMQVAVUPVGVLVVCQVVAMJRZVCUUPVVAMQWCVVDUUOVVDQVUTMJRZVAJOUUOVUTMQVAWEVVEUUMVAV
    VEQVUSMJRZVCUUMVUSMQWCVVFUULVVFQUUGUTXAVIZNZUTHVBZUUKSZMJRZUULVUSVVJMQVUSVAVUNQJRZVAVUOQJRZSVVJV
    UNVUOQVAVJVVLVVIVVMUUKVVLVAUTVUMVIZVVGNZUTHVBZQJRZVVIVUNVVPQVAUTVUMXAVKVLVVQVAVVOQJRZUTHVBVVIVVO
    UTQVAVMVVRVVHUTVVRVAVVNQJRZVAVVGQJRZNVVHVVNVVGQVAUNVVSUUGVVTVVGVVSVAUUHQJRUUGVVNUUHQVAVHUTQVNZVL
    UTQVAUGUJVVGQVAVOUHUJVPUJUJZVVMVAXOQJRUUKVUOXOQVAVUOQYERXOWLYDDQUXEVLADQUGUJVLAQVAUGUJVRUJVLVVKQ
    VVIMJRZQUUKMJRZSUULVVIUUKMQVJVWCUUJVWDUUKVWCQVVHMJRZUTHVBUUJVVHUTMQVMVWEUUIUTVWEQUUGMJRZQVVGMJRZ
    NUUIUUGVVGMQUNVWFUUGVWGUUHUUGMQVOVWGQUVOMJZRUUHVVGUVOMQCUTMVNVLUTMQUGUJUHUJVPUJZUUKMQVOVRUJUJWBU
    JUIUJWBUJUJUJVULQVUNQWQRZSQJZVEZMJRZUVBXCVWLMQVHQXAWQVFVLVWMQVAVWKRZVCZVAJOZVCZMJRZUVBVWLVWQMQVA
    VWKVGVLVWRQVWPMJRZVCUVBVWPMQWCVWSUVAVWSQVWOMJRZVAJOUVAVWOMQVAWEVWTUUSVAVWTQVWNMJRZVCUUSVWNMQWCVX
    AUURVXAQVVIUUQSZMJRZUURVWNVXBMQVWNVVLVAVWJQJRZSVXBVUNVWJQVAVJVVLVVIVXDUUQVWBVXDVAXLQJRUUQVWJXLQV
    AVWJQYGRXLWPYFDQVUDVLBDQUGUJVLBQVAUGUJVRUJVLVXCVWCQUUQMJRZSUURVVIUUQMQVJVWCUUJVXEUUQVWIUUQMQVOVR
    UJUJWBUJUIUJWBUJUJUJUHUJZWAUJUKULWFWJWJXFWTYKXFMWORZMWSRZNZMJOZWTXDVXIMXBVXGXCVXHXBUUGUVONZUTHVB
    ZUUKSZVCZVAJZOZVCZVXGXBUVDXAVDZUVFSVAJZVEZVXQUTVAXAWMVFZVXTQVXSRZVCZQJOZVCZVXQQVXSVGZVYDVXPVYDUU
    HUVONZUTHZVBZXOSZVCZQJOZVXPVYCVYKQVYBVYJVYBUXIVHXAVIZNZVHHZVBZXOSZVYJVYBQVXRVAJRZQUWIRZSVYQVXRUV
    FVAQVJVYRVYPVYSXOVYRQUWKVYMNZVHHVBZVAJRZVYPVXRWUAVAQVHUVDXAVKVLWUBQVYTVAJRZVHHVBVYPVYTVHVAQVMWUC
    VYNVHWUCQUWPRZQVYMVAJRZNVYNUWKVYMVAQUNWUDUXIWUEVYMWUDQUWTRUXIUWKUWSVAQUXAVLVHVAQUGUJVYMVAQVOUHUJ
    VPUJUJZVYSQUXCRZXOUVFUUKVAQUXFVLAVAQUGZUJVRUJZVYPVYIXOXOVYPUXIUWBNZVHHVBZVYIVYNWUJVHUXIUXIVYMUWB
    UXIUECVHMVNZUHVPVYIWUKVYGWUJUTVHVHVYHVIUXNUXMNWUJUUHUVOUTVHVSUXNUXIUXMUWBUXPUXOUHUJVTWAUJZXOUEZV
    RUJWBUIVXPVYLVXNVYKVAQQVXORQVXMVAJRZVCVYKVXMVAQWCWUOVYJWUOQVXLVAJRZWUGSVYJVXLUUKVAQVJWUPVYIWUGXO
    WUPQVXKVAJRZUTHVBVYIVXKUTVAQVMWUQVYGUTWUQQUYBRZQUVOVAJRZNVYGUUGUVOVAQUNWURUUHWUSUVOUTVAQUGUVOVAQ
    VOUHUJVPUJZWUHVRUJWBUJWDZWAUJWBUJUJVXGVXQVXGMUWBVHHZWKVDZMWMRZSMJZVEZEJRZVXQWNWVFEMVHMWKWMVFVLWV
    GMVAWVERZVCZVAJOZVCZEJRZVXQWVFWVKEMVAWVEVGVLWVLMWVJEJRZVCVXQWVJEMWCWVMVXPWVMMWVIEJRZVAJOVXPWVIEM
    VAWEWVNVXNVAWVNMWVHEJRZVCVXNWVHEMWCWVOVXMWVOMUUGUTWKVIZNZUTHVBZUUKSZEJRZVXMWVHWVSEMWVHVAWVCMJRZV
    AWVDMJRZSWVSWVCWVDMVAVJWWAWVRWWBUUKWWAVAUTWVBVIZWVPNZUTHVBZMJRZWVRWVCWWEMVAUTWVBWKVKVLWWFVAWWDMJ
    RZUTHVBWVRWWDUTMVAVMWWGWVQUTWWGVAWWCMJRZVAWVPMJRZNWVQWWCWVPMVAUNWWHUUGWWIWVPWWHVAVWHRUUGWWCUVOMV
    AVHUTMVNZVLUTMVAUGUJWVPMVAVOUHUJVPUJUJZWWBVAYTRUUKWVDXSMVAWVDYLXSWLYDDMUXEVLYQUJVLAMVAUGUJVRUJVL
    WVTMWVREJRZMUUKEJRZSVXMWVRUUKEMVJWWLVXLWWMUUKWWLMWVQEJRZUTHVBVXLWVQUTEMVMWWNVXKUTWWNMUUGEJRZMWVP
    EJRZNVXKUUGWVPEMUNWWOUUGWWPUVOUUGEMVOWWPMUTEGZEJRUVOWVPWWQEMCUTEVNVLUTEMUGUJUHUJVPUJZUUKEMVOVRUJ
    UJWBUJUIUJWBUJUJUJZWAUJXCVXLUUQSZVCZVAJZOZVCZVXHXCVXRUYGSVAJZVEZWXDUTVAXAWQVFZWXFQWXERZVCZQJOZVC
    ZWXDQWXEVGZWXJWXCWXJVYIXLSZVCZQJOZWXCWXIWXNQWXHWXMWXHVYPXLSZWXMWXHVYRQUYTRZSWXPVXRUYGVAQVJVYRVYP
    WXQXLWUFWXQQVUBRZXLUYGUUQVAQVUEVLBVAQUGZUJVRUJZVYPVYIXLXLWUMXLUEZVRUJWBUIWXCWXOWXAWXNVAQQWXBRQWW
    TVAJRZVCWXNWWTVAQWCWYBWXMWYBWUPWXRSWXMVXLUUQVAQVJWUPVYIWXRXLWUTWXSVRUJWBUJWDZWAUJWBUJUJVXHWXDVXH
    MWVCMWQRZSMJZVEZEJRZWXDWRWYFEMVHMWKWQVFVLWYGMVAWYERZVCZVAJOZVCZEJRZWXDWYFWYKEMVAWYEVGVLWYLMWYJEJ
    RZVCWXDWYJEMWCWYMWXCWYMMWYIEJRZVAJOWXCWYIEMVAWEWYNWXAVAWYNMWYHEJRZVCWXAWYHEMWCWYOWWTWYOMWVRUUQSZ
    EJRZWWTWYHWYPEMWYHWWAVAWYDMJRZSWYPWVCWYDMVAVJWWAWVRWYRUUQWWKWYRVAUUBRUUQWYDXTMVAWYDYMXTWPYFDMVUD
    VLYRUJVLBMVAUGUJVRUJVLWYQWWLMUUQEJRZSWWTWVRUUQEMVJWWLVXLWYSUUQWWRUUQEMVOVRUJUJWBUJUIUJWBUJUJUJZW
    AUJUHUIWTVXJMWOWSUFZWAUJUKULWJYHWTYIWTYJUAWTYCPWTYHPWTQYBWTXQPWTYSPWTXOXINZUUESXQWTXUBUUEWTXOXHN
    ZXJSXUBWTXUCXJWTXPXUCXPWTXRUAXPXUCXHXOURUSUOWTXFXJWTWTPWTXFPWTUCWTWTWTXFWTUEZWTVXJXFXUAVXIXDMVXG
    XBVXHXCVXGVXQXBWWSVXQVXTXBVXQVYEVXTVXPVYDVXPVYLVYDWVAVYKVYCQVYJVYBVYJVYQVYBVYIVYPXOXOVYPVYIVYNVY
    GVHUTUTVYOVIVVNUTVYMVHHVIZNVYGUXIVYMVHUTVSVVNUUHXUEUVOVWAXUEWWCUVOVYMUWBVHUTWULWGWWJUJUHUJVTWAZW
    UNVRVYBVYQWUIWAUJWBUIUJWBVXTVYEVYFWAUJXBVXTVYAWAUJUJVXHWXDXCWYTWXDWXFXCWXDWXKWXFWXCWXJWXCWXOWXJW
    YCWXNWXIQWXMWXHWXMWXPWXHVYIVYPXLXLXUFWYAVRWXHWXPWXTWAUJWBUIUJWBWXFWXKWXLWAUJXCWXFWXGWAUJUJUHUIUJ
    UKULXFXKPXFXJPQXEUMXFXFXKXJXFUEXKUVCXJVXFUUPXHUVBXIUUPUVHXHUUPUVMUVHUUOUVLUUOUWAUVLUYFUVTUVKMUVS
    UVJUVSUWGUVJUVRUWFXSXSUWFUVRUWDUVPVHUTUTUWEVIWWCUTUWCVHHVIZNUVPUWBUWCVHUTVSWWCUVOXUGUUHWWJXUGVVN
    UUHUWCUXIVHUTUXLWGVWAUJUHUJVTWAZUXRVRUVJUWGUXHWAUJWBUIUJWBUVHUVMUVNWAUJXHUVHUVIWAUJUVBUYIXIUVBUY
    NUYIUVAUYMUVAUYRUYMVUJUYQUYLMUYPUYKUYPUYSUYKUVRUWFXTXTXUHVUHVRUYKUYSVUGWAUJWBUIUJWBUYIUYNUYOWAUJ
    XIUYIUYJWAUJUHUJUKULUOUPXOXHXIUQUOUUEWTUUFUAUPXOXIXLUQUOWTWTXQYSXUDYSXQUUDWAUKULWFWTWTYCYHXUDYCY
    OYHYAYNMXSYLXTYMYLXSYQWAYMXTYRWAUHUIYHYOYPWAUJUKULWHWI $.
$}

$( q20_5: PM *20.5, Vol. I (1910) p. 204: |- : (ix)(ph x) e. z^(ps z) . <-> . ps{(ix)(ph x)}. The description has a larger scope than the class (p. 204). $)
${
  $d m ph $.
  $d m ph! $.
  $d m ps $.
  $d m w! $.
  $d m x $.
  $d m x! $.
  $d m y $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps v $.
  $d ps w! $.
  $d ps x $.
  $d ps x! $.
  $d ps y $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v y $.
  $d w! x $.
  $d w! x! $.
  $d w! y $.
  $d x x! $.
  $d x! y $.
  q20_5 $p |- ( ( desc ph ( \ y . ( cls ( \ ph! . ( y e. ph! ) ) ps ) ) ) <-> ( desc ph ps ) ) $=
    ( wmem tlam-p1 wcls tlam wdesc v.x v.m t2_08 wident wfiff wa wi wap t3_27 t3_26 qsyl wb
    q20_3 ded-a ded-iff qcomp desc-from cv-refl v.v v.x_p wapp1 wall wn wall-p1 wap-p1 wex-p1
    df-cls v.w_p df-ex-p1 bt-and1 df-fiff cv-red1 cv-ball10 bt-iff1 cv-bapp0 cv-bapp1 cv-trans
    cv-bvac1 cv-iff cv-all0 df-mem cv-and bt-iff0 cv-bap0 cv-cbv0 cv-sym cv-neg cv-all1
    cv-bneg1 cv-cbv1 cv-red0 cv-bneg0 cv-ball01 bt-and0 cv-bvac0 cv-imp cv-mp ded-desc ded-iffr
    qiffI )
    CDABEZBFZGZAHZIZCDIZWOWNJCWMKWNLWNCJKMJHNZDKBEZBFZGZOZOZWOPWNWPKWMQZOZOZWOPXAWPKDQZOZWOXAWPXEXAW
    TWPWNWTRZWPWSSTWSXEXAWSXEUAZXAKBDUBZUCXAWTWSXGWPWSRTUDUEJCDKUFTXAXDWOWOWNWNWTXCWNUGZWPWPWSXBWPUG
    ZWSUHUIUJZUHDQZUAZUHHUKZKUIUJZOZULZUIFZUMZULZXBWSXLUHHZDNZUIWRUNZOUIFZUOZYAUHUIDWRUPZYFUQYEUNZUL
    ZUQFUMZULZYAUQYEURZYJXTYJUHUQUJZXMUAZUHHZUKZKUQUJZOZULZUQFUMZXTYIYSUQYHYRYHJUQUJZJDQZUAZJHZUKZYQ
    OZYRYHUQYCUIFUNZUQYDUIFUNZOUUFYCYDUIUQUSUUGUUEUUHYQUUGUQJYBQZUUBUAZJHUKZUIFUNZUUEYCUUKUIUQJYBDUT
    VAUULUQUUJUIFUNZJHUKUUEUUJJUIUQVBUUMUUCJUUMUQUUIUIFUNZUQUUBUIFUNZUAUUCUUIUUBUIUQVCUUNUUAUUOUUBUU
    NUQJUIUJZUIFUNUUAUUIUUPUIUQUHJUIVDVAJUIUQVEVFUUBUIUQVGVHVFVIVFVFUUHUQXPUIFUNZYQYDXPUIUQYDUIKBUJZ
    BFUNXPWQUURBUIKBVJVAKBUIVEVFVAKUIUQVEZVFVKVFZUUEYPYQYQYPUUEYNUUCUHJJYOQJYMUHHQZJXMUHHQZUAUUCYMXM
    UHJVLUVAUUAUVBUUBUHJUQVDUHJDVMVHVFVNVOYQUGZVKVFVPVQXTYTXRYSUIUQUQXSUNUQXQUIFUNZULYSXQUIUQVRUVDYR
    UVDUQXOUIFUNZUUQOYRXOXPUIUQUSUVEYPUUQYQUVEUQXNUIFUNZUHHUKYPXNUHUIUQVBUVFYNUHUVFUQXLUIFUNZUQXMUIF
    UNZUAYNXLXMUIUQVCUVGYMUVHXMUHUIUQVEXMUIUQVGVHVFVIVFUUSVKVFVPVFVSZVOVFVPVFVFXBYAXBKUUAJHZDNZUQWKU
    NZOUQFZUOZAHQZYAWLUVNAKJUQDWKUPVTUVOKUIUVMUNZULZUIFUMZULZAHQZYAUVNUVSAKUIUVMURVTUVTKUVRAHQZULYAU
    VRAKWAUWAXTUWAKUVQAHQZUIFUMXTUVQAKUIWBUWBXRUIUWBKUVPAHQZULXRUVPAKWAUWCXQUWCKXOAUIUJZOZAHQZXQUVPU
    WEAKUVPUIUVKUQFUNZUIUVLUQFUNZOUWEUVKUVLUQUIUSUWGXOUWHUWDUWGUIUHUVJQZXMUAZUHHUKZUQFUNZXOUVKUWKUQU
    IUHUVJDUTVAUWLUIUWJUQFUNZUHHUKXOUWJUHUQUIVBUWMXNUHUWMUIUWIUQFUNZUIXMUQFUNZUAXNUWIXMUQUIVCUWNXLUW
    OXMUWNUIYMUQFUNXLUWIYMUQUIJUHUQVDZVAUHUQUIVEVFXMUQUIVGVHVFVIVFVFUWHUIAUQUJZUQFUNUWDUVLUWQUQUIUVL
    UQABUJZBFUNUWQWJUWRBUQABVJVAABUQVEVFVAAUQUIVEVFVKVFVTUWFKXOAHQZKUWDAHQZOXQXOUWDAKWCUWSXOUWTXPXOA
    KWDAKUIVDVKVFVFVPVFVQVFVPVFVFVFZVOVFVKVKWOUGWEWFWGWNWOJCDKWOLWOXFOZWTWNUXBWPWSUXBXFWPWOXFRZWPXES
    TWSXEUXBXHUXBXIUCUXBXFXEUXCWPXERTWHUEXCWNPWTWNPJCWMKUFXCWTWNWNWPWPXBWSXKXBYAWSUXAYAYFWSYAYKYFXTY
    JXTYTYJUVIYSYIUQYRYHYRUUFYHYPUUEYQYQUUEYPUUCYNJUHUHUUDQUWIUHUUBJHQZUAYNUUAUUBJUHVLUWIYMUXDXMUWPJ
    UHDVMVHVFVNVOUVCVKYHUUFUUTVOVFVPVQVFVPYFYKYLVOVFWSYFYGVOVFVFVKXJWEWFTWGWI $.
$}

$( the-mem-pred: *20.5 at a predicative function. $)
${
  $d m ph $.
  $d m ph! $.
  $d m ps! $.
  $d m w! $.
  $d m x $.
  $d m x! $.
  $d m y $.
  $d m z $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps! v $.
  $d ps! w! $.
  $d ps! x $.
  $d ps! x! $.
  $d ps! y $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v y $.
  $d v z $.
  $d w! x $.
  $d w! x! $.
  $d w! y $.
  $d w! z $.
  $d x x! $.
  $d x z $.
  $d x! y $.
  $d x! z $.
  $d y z $.
  the-mem-pred $p |- ( ( desc ph ( \ y . ( cls ( \ ph! . ( y e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) <-> ( desc ph ( \ z . ( ps! z ) ) ) ) $=
    ( wapp1 tlam wmem tlam-p1 wcls wdesc v.x v.m t2_08 wident wfiff wa wi wap t3_27 t3_26 qsyl
    wb mem-pred ded-a ded-iff qcomp desc-from cv-refl cv-bapp0 cv-and cv-imp cv-mp v.v v.x_p
    wall wn wall-p1 wap-p1 wex-p1 df-cls v.w_p df-ex-p1 bt-and1 df-fiff cv-red1 cv-ball10
    bt-iff1 cv-bapp1 cv-trans cv-bvac1 cv-iff cv-all0 df-mem bt-iff0 cv-red0 cv-cbv0 cv-sym
    cv-neg cv-all1 cv-bneg1 cv-cbv1 cv-bneg0 cv-ball01 bt-and0 cv-bvac0 ded-desc ded-iffr qiffI
    )
    EBDFBGZACHZCIZJZAGZKZEWJKZWPWOLEWNMWONWOELMOLGPZWJMCHZCIZJZQZQZWPRWOWQMWNSZQZQZWPRXBWQMDFZQZWPXB
    WQXFXBXAWQWOXATZWQWTUAUBWTXFXBWTXFUCZXBMBCDUDZUEXBXAWTXHWQWTTUBUFUGWQMWJSZQZWPRXGWPRLEWJMUHXLXGW
    PWPWQWQXKXFWQUIZBMDUJZUKWPUIZULUMUBXBXEWPWPWOWOXAXDWOUIZWQWQWTXCXMWTUNUOFZUNWJSZUCZUNGUPZMUOFZQZ
    UQZUOIZURZUQZXCWTXQUNGZWJPZUOWSUSZQUOIZUTZYFUNUOWJWSVAZYKVBYJUSZUQZVBIURZUQZYFVBYJVCZYOYEYOUNVBF
    ZXRUCZUNGZUPZMVBFZQZUQZVBIURZYEYNUUDVBYMUUCYMLVBFZLWJSZUCZLGZUPZUUBQZUUCYMVBYHUOIUSZVBYIUOIUSZQU
    UKYHYIUOVBVDUULUUJUUMUUBUULVBLYGSZUUGUCZLGUPZUOIUSZUUJYHUUPUOVBLYGWJVEVFUUQVBUUOUOIUSZLGUPUUJUUO
    LUOVBVGUURUUHLUURVBUUNUOIUSZVBUUGUOIUSZUCUUHUUNUUGUOVBVHUUSUUFUUTUUGUUSVBLUOFZUOIUSUUFUUNUVAUOVB
    UNLUOUJVFLUOVBVIVJUUGUOVBVKVLVJVMVJVJUUMVBYAUOIUSZUUBYIYAUOVBYIUOMCFZCIUSYAWRUVCCUOMCVNVFMCUOVIV
    JVFMUOVBVIZVJUKVJZUUJUUAUUBUUBUUJUUFLDFZUCZLGUPZUUAUUHUVGLUUFUUFUUGUVFUUFUIBLDUJZVLVMUUAUVHYSUVG
    UNLLYTSLYRUNGSZLXRUNGSZUCUVGYRXRUNLVOUVJUUFUVKUVFUNLVBUJUVKLUNDFZUNGSUVFXRUVLUNLBUNDUJZVPUNLDUJV
    JVLVJVQVRVJUUBUIZUKVJVSVTYEUUEYCUUDUOVBVBYDUSVBYBUOIUSZUQUUDYBUOVBWAUVOUUCUVOVBXTUOIUSZUVBQUUCXT
    YAUOVBVDUVPUUAUVBUUBUVPVBXSUOIUSZUNGUPUUAXSUNUOVBVGUVQYSUNUVQVBXQUOIUSZVBXRUOIUSZUCYSXQXRUOVBVHU
    VRYRUVSXRUNUOVBVIXRUOVBVKVLVJVMVJUVDUKVJVSVJWBZVRVJVSVJVJXCYFXCMUUFLGZWJPZVBWLUSZQVBIZUTZAGSZYFW
    MUWEAMLVBWJWLVAVPUWFMUOUWDUSZUQZUOIURZUQZAGSZYFUWEUWJAMUOUWDVCVPUWKMUWIAGSZUQYFUWIAMWCUWLYEUWLMU
    WHAGSZUOIURYEUWHAMUOWDUWMYCUOUWMMUWGAGSZUQYCUWGAMWCUWNYBUWNMXTAUOFZQZAGSZYBUWGUWPAMUWGUOUWBVBIUS
    ZUOUWCVBIUSZQUWPUWBUWCVBUOVDUWRXTUWSUWOUWRUOUNUWASZXRUCZUNGUPZVBIUSZXTUWBUXBVBUOUNUWAWJVEVFUXCUO
    UXAVBIUSZUNGUPXTUXAUNVBUOVGUXDXSUNUXDUOUWTVBIUSZUOXRVBIUSZUCXSUWTXRVBUOVHUXEXQUXFXRUXEUOYRVBIUSX
    QUWTYRVBUOLUNVBUJZVFUNVBUOVIVJXRVBUOVKVLVJVMVJVJUWSUOAVBFZVBIUSUWOUWCUXHVBUOUWCVBACFZCIUSUXHWKUX
    ICVBACVNVFACVBVIVJVFAVBUOVIVJUKVJVPUWQMXTAGSZMUWOAGSZQYBXTUWOAMWEUXJXTUXKYAXTAMWFAMUOUJUKVJVJVSV
    JVTVJVSVJVJVJZVRVJUKUKXOULUMWGWOWPLEWJMWPNWPXGQZWORWPXLQZWORUXMXAWOUXMWQWTUXMXGWQWPXGTZWQXFUAUBW
    TXFUXMXIUXMXJUEUXMXGXFUXOWQXFTUBWHUGXDWORXAWORLEWNMUHXDXAWOWOWQWQXCWTXMXCYFWTUXLYFYKWTYFYPYKYEYO
    YEUUEYOUVTUUDYNVBUUCYMUUCUUKYMUUAUUJUUBUUBUUAYRUVLUCZUNGUPZUUJYSUXPUNYRYRXRUVLYRUIUVMVLVMUUJUXQU
    UHUXPLUNUNUUISUWTUNUUGLGSZUCUXPUUFUUGLUNVOUWTYRUXRUVLUXGUXRUNUVFLGSUVLUUGUVFLUNUVIVPLUNDUJVJVLVJ
    VQVRVJUVNUKYMUUKUVEVRVJVSVTVJVSYKYPYQVRVJWTYKYLVRVJVJUKXPULUMUBUXMUXNWOWOWPWPXGXLXOWQWQXFXKXMXKX
    FXNVRUKUKXPULUMWGWI $.
$}

$( q20_51: PM *20.51, Vol. I (1910) p. 204: |- :. (ix)(ph x) = b . <-> : (ix)(ph x) e. alpha . <->_alpha . b e. alpha. The description has a larger scope than the class (p. 204). An apparent variable alpha is an apparent variable ps!, with z^(ps!z) for alpha: *20.07. PM's b is the variable vb, since b is a formula variable in the file. $)
${
  $d g! i $.
  $d g! ph $.
  $d g! ph! $.
  $d g! ps! $.
  $d g! t $.
  $d g! u $.
  $d g! v $.
  $d g! vb $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! y $.
  $d g! z $.
  $d i ph $.
  $d i ph! $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i w! $.
  $d i x $.
  $d i x! $.
  $d i y $.
  $d i z $.
  $d ph ps! $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph w! $.
  $d ph x $.
  $d ph! ps! $.
  $d ph! t $.
  $d ph! u $.
  $d ph! v $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps! t $.
  $d ps! u $.
  $d ps! v $.
  $d ps! vb $.
  $d ps! w! $.
  $d ps! x! $.
  $d ps! y $.
  $d t u $.
  $d t v $.
  $d t w! $.
  $d t x $.
  $d t x! $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w! $.
  $d u x $.
  $d u x! $.
  $d u y $.
  $d u z $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v y $.
  $d v z $.
  $d vb w! $.
  $d vb x! $.
  $d vb y $.
  $d w! x $.
  $d w! x! $.
  $d w! y $.
  $d w! z $.
  $d x x! $.
  $d x z $.
  $d x! y $.
  $d x! z $.
  $d y z $.
  q20_51 $p |- ( ( desc ph ( \ y . ( y = vb ) ) ) <-> ( fiff ( \ ps! . ( desc ph ( \ y . ( cls ( \ ph! . ( y e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) ) ( \ ps! . ( cls ( \ ph! . ( vb e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) ) $=
    ( wident tlam wdesc wapp1 wmem tlam-p1 wcls wfiff-p1 v.w_p wb wall-p1 wi v.g_p wap-p1 wa
    the-mem-pred ded-a q14_17 t2_08 ded-iff cv-refl df-fiff-p1 v.t wap v.u wall wn v.x v.v
    wfiff wex df-desc cv-red1 df-ex cv-bneg1 cv-ball10 bt-and0 df-fiff cv-red0 bt-iff0 cv-bap0
    bt-ident-l cv-trans cv-iff cv-cbv0 cv-ball00 cv-bvac0 bt-ident-r cv-all0 cv-bapp0 cv-and
    bt-and1 cv-bvac1 cv-bapp1 cv-neg cv-bneg0 cv-sym cv-all1 cv-imp cv-mp ax-10.1-p1 bt-iff1
    qsyl qcomp t4_22 mem-pred t4_21 qiffMp v.x_p v.i wex-p1 df-cls df-ex-p1 cv-ball01 df-mem
    cv-bsh0 cv-cbv1 cv-ball11 q10_11_21-p1 ded-iffr qiffI )
    EAFGAHIZEBDJBHZACKZCLZMZAHZIZDLZXIFCKZCLZMZDLZNZXHEBOJBHZXKMZAHZIZYAXQMZPZOLZQZRXHXTRXHSYGXHEBSJ
    BHZXKMZAHZIZYIXQMZPZRXHSYGTZRXHYLFSJZPZYPYMPZUAYNXHYQYRXHYLEYIIZPZYSYPPZUAYQXHYTUUAYTXHABCSEUBZU
    CXHEYAIZFOJZPZOLZQZUUAXHEXIIZDLZFDJDLZNZRXHUUGRXHUUKXHXHUUKPZXHABDEFUDZUCXHUEUFXHXHUUKUUGXHUGZUU
    KOUUITZOUUJTZPZOLQZUUGOUUIUUJUHZUUQUUEOUUOUUCUUPUUDUUOUIEUJZUIUKGZPZUIHULZUKOJZUAZUMZUKHZULZUMZU
    UCUUOOEUNUOGZUNHZUPZUOXIUJZUAUOHZUQZDLTZUVIUUHUVODOUNEXIUOURUSUVPOUKUVNUJZUMZUKHULZUMZDLTZUVIUVO
    UVTDOUKUVNUTUSUWAOUVSDLTZUMUVIUVSDOVAUWBUVHUWBOUVRDLTZUKHULUVHUVRUKDOVBUWCUVFUKUWCOUVQDLTZUMUVFU
    VQDOVAUWDUVEUWDOUVCUKDJZUAZDLTZUVEUVQUWFDOUVQUKUVLUOHUJZUKUVMUOHUJZUAUWFUVLUVMUOUKVCUWHUVCUWIUWE
    UWHUKUKEUJZUKUVKUJZPZUKHZULZUOHUJZUVCUVLUWNUOUKUKEUVKVDVEUWOUKUUTUIUOGZPZUIHULZUOHUJZUVCUWNUWRUO
    UKUWLUWQUKUIUIUWMUJUIUWJUKHUJZUIUWKUKHUJZPUWQUWJUWKUKUIVFUWTUUTUXAUWPUKUIEVGUXAUIUKUOGZUKHUJUWPU
    WKUXBUKUIUNUKUOVHVEUKUIUOVHVIVJVIVKVEUWSUKUWQUOHUJZUIHULUVCUWQUOUKUIVLUXCUVBUIUXCUKUUTUOHUJZUKUW
    PUOHUJZPUVBUUTUWPUOUKVFUXDUUTUXEUVAUUTUOUKVMUOUKUIVNVJVIVOVIVIVIZUWIUKUODJZUOHUJUWEUVMUXGUOUKBUO
    DVPZVEUOUKDVPVIVQVIUSUWGOUVCDLTZOUWEDLTZUAUVEUVCUWEDOVRUXIUVCUXJUVDUVCDOVSZUKDOVTVQVIVIWAVIVOVIW
    AVIVIVIZUVIEUKUIGUKHZUPZUIYAUJZUAUIHZUQZUUCUVIUNUXPUJZUMZUNHULZUMZUXQUVHUXTUVHUUTUIUNGZPZUIHZULZ
    UNOJZUAZUMZUNHULZUXTUVFUYHUKUNUNUVGUJUNUVEUKHUJZUMUYHUVEUKUNWBUYJUYGUYJUNUVCUKHZUJZUNUVDUKHUJZUA
    UYGUVCUVDUKUNVCUYLUYEUYMUYFUYLUNUVBUKHZUJZUIHULUYEUVBUKUNUIVLUYOUYCUIUYOUNUUTUKHZUJZUNUVAUKHZUJZ
    PUYCUUTUVAUKUNVFUYQUUTUYSUYBUUTUKUNVMUKUNUIVNVJVIVOVIZUKUNOVPVQVIWAVIVKZUYHUXSUNUYGUXRUYGUOEUJZU
    OUNGZPZUOHZULZUYFUAZUXRUYEVUFUYFUYFVUFUYEVUDUYCUOUIUIVUEUJUIVUBUOHUJZUIVUCUOHUJZPUYCVUBVUCUOUIVF
    VUHUUTVUIUYBUOUIEVGUOUIUNVHVJVIVKWCZUYFUGZVQUXRVUGUXRUNUXNUIHZUJZUNUXOUIHUJZUAVUGUXNUXOUIUNVCVUM
    VUFVUNUYFVUMUNUNEUJZUNUXMUJZPZUNHZULZUIHZUJZVUFUXNVUSUIUNUNEUXMVDZVEVVAUNVUBUOUIGZPZUOHULZUIHUJZ
    VUFVUSVVEUIUNVUQVVDUNUOUOVURUJUOVUOUNHZUJZUOVUPUNHUJZPVVDVUOVUPUNUOVFVVHVUBVVIVVCUNUOEVGVVIUOUNU
    IGZUNHUJVVCVUPVVJUNUOUKUNUIVHZVEUNUOUIVHVIVJVIVKVEVVFUNVVDUIHUJZUOHULVUFVVDUIUNUOVLVVLVUDUOVVLUN
    VUBUIHUJZUNVVCUIHUJZPVUDVUBVVCUIUNVFVVMVUBVVNVUCVUBUIUNVMUIUNUOVNVJVIVOVIVIVIZVUNUNUIOJZUIHUJUYF
    UXOVVPUIUNBUIOVPVEUIUNOVPVIVQVIZWCVIWAVOVIWAUXQUYAUNUXPUTZWCVIUUCUXQUKEYAUIURZWCVIVIFDOVTZVJWDVI
    WEWFUUGSUUFTZRUUGUUARSUUFWGUUGUUGVWAUUAUUGUGVWAUVCUKSJZUAZUMZUKHZULZUMZYPPZUUAVWASUUCOLTZSUUDOLZ
    TZPVWHUUCUUDOSWHVWIVWGVWKYPVWISUVLUOYAUJZUAUOHZUQZOLTZVWGUUCVWNOSUNEYAUOURUSVWOSUKVWMUJZUMZUKHUL
    ZUMZOLTZVWGVWNVWSOSUKVWMUTUSVWTSVWROLTZUMVWGVWROSVAVXAVWFVXASVWQOLTZUKHULVWFVWQUKOSVBVXBVWDUKVXB
    SVWPOLTZUMVWDVWPOSVAVXCVWCVXCSUVEOLTZVWCVWPUVEOSVWPUWHUKVWLUOHUJZUAUVEUVLVWLUOUKVCUWHUVCVXEUVDUX
    FVXEUKUOOJZUOHZUJUVDVWLVXFUOUKBUOOVPZVEUOUKOVPVIVQVIUSVXDSUVCOLTZSUVDOLTZUAVWCUVCUVDOSVRVXIUVCVX
    JVWBUVCOSVSZUKOSVTVQVIVIWAVIVOVIWAVIVIVIFOSVTVJVIZVWGYSYPYPVWGUXNUIYIUJZUAUIHZUQZYSVWGUNVXNUJZUM
    ZUNHULZUMZVXOVWFVXRVWFUYEUNSJZUAZUMZUNHULZVXRVWDVYBUKUNUNVWEUJUNVWCUKHUJZUMVYBVWCUKUNWBVYDVYAVYD
    UYLUNVWBUKHUJZUAVYAUVCVWBUKUNVCUYLUYEVYEVXTUYTUKUNSVPVQVIWAVIVKZVYBVXQUNVYAVXPVYAVUFVXTUAZVXPUYE
    VUFVXTVXTVUJVXTUGZVQVXPVYGVXPVUMUNVXMUIHUJZUAVYGUXNVXMUIUNVCVUMVUFVYIVXTVVOVYIUNUISJZUIHUJVXTVXM
    VYJUIUNBUISVPVEUIUNSVPVIVQVIZWCVIWAVOVIWAVXOVXSUNVXNUTZWCVIYSVXOUKEYIUIURZWCVIYPUGZVJVIWEWFWIWJY
    LYSYPWKWIXHYMYPPZYRVYOXHFBCSWLZUCVYOYRYMYPWMWNWIWJYLYPYMWKWIXHXHYNYOUUNYNUVCUOWOJZUOSJZPZUOHULZU
    KWOJZUAZUMZWOLQZUMZUAZUMZUKHZULZUMZVYTFWOJZUAZUMZWOLZQZUMZPZYOYLWUJYMWUPYLUXNUIYKUJZUAUIHZUQZWUJ
    UKEYKUIURZWUTUOWUSUJZUMZUOHZULZUMZWUJUOWUSUTZWVEWUIWVEUUTUIWPGZPZUIHZULZVYTWPWOJZUAZUMZWOLQZUMZU
    AZUMZWPHULZWUIWVEVUOUNWPGZPZUNHZULZVYQUOYIUJZPZUOHULZWVLUAZUMZWOLQZUMZUAZUMZWPHULZWVSWVCWWLUOWPW
    PWVDUJWPWVBUOHUJZUMWWLWVBUOWPWBWWNWWKWWNWPVUOUVJPZUNHULZWWFVYQUAZUMZWOLQZUMZUAZUOHUJZWWKWVBWXAUO
    WPWVBUOVULUJZUOWURUIHUJZUAWXAUXNWURUIUOVCWXCWWPWXDWWTWXCUOVUTUJZWWPUXNVUSUIUOVVBVEWXEUOVUQUIHUJZ
    UNHULWWPVUQUIUOUNVLWXFWWOUNWXFUOVUOUIHUJZUOVUPUIHUJZPWWOVUOVUPUIUOVFWXGVUOWXHUVJVUOUIUOVMWXHUOVV
    JUIHUJUVJVUPVVJUIUOVVKVEUIUOUNVNVIVJVIVOVIVIZWXDUOWWFUIWOJZUAZUMZWOLQZUMZUIHUJZWWTWURWXNUIUOWURU
    IUYFUNHZYIUPZOXKTZUAOLZWQZAHUJZWXNYJWXTAUIUNOYIXKWRVEWYAUIWOWXSTZUMZWOLQZUMZAHUJZWXNWXTWYEAUIWOW
    XSWSVEWYFUIWYDAHUJZUMWXNWYDAUIWBWYGWXMWYGUIWYCAHUJZWOLQWXMWYCAUIWOWTWYHWXLWOWYHUIWYBAHUJZUMWXLWY
    BAUIWBWYIWXKWYIUIWWFAWOJZUAZAHUJZWXKWYBWYKAUIWYBWOWXQOLTZWOWXROLTZUAWYKWXQWXROWOVRWYMWWFWYNWYJWY
    MWOUOWXPUJZWWDPZUOHULZOLTZWWFWXQWYQOWOUOWXPYIVDUSWYRWOWYPOLTZUOHULWWFWYPUOOWOVBWYSWWEUOWYSWOWYOO
    LTZWOWWDOLTZPWWEWYOWWDOWOWHWYTVYQXUAWWDWYTWOVXFOLZTVYQWYOVXFOWOUNUOOVPZUSUOOWOVTVIZWWDOWOVSVJVIV
    OVIVIWYNWOAOJZOLTWYJWXRXUEOWOWXROACJZCLZTXUEXJXUFCOACXAZUSACOVTVIUSAOWOVTVIZVQVIVEWYLUIWWFAHUJZU
    IWYJAHZUJZUAWXKWWFWYJAUIVCXUJWWFXULWXJWWFAUIVMAUIWOVPZVQVIVIWAVIWDVIWAVIVIVIVEWXOUOWXMUIHUJZUMWW
    TWXMUIUOWBXUNWWSXUNUOWXLUIHUJZWOLQWWSWXLUIUOWOWTXUOWWRWOXUOUOWXKUIHUJZUMWWRWXKUIUOWBXUPWWQXUPUOW
    WFUIHUJZUOWXJUIHUJZUAWWQWWFWXJUIUOVCXUQWWFXURVYQWWFUIUOVMUIUOWOVPZVQVIWAVIWDVIWAVIVIVQVIVEWXBWPW
    WPUOHUJZWPWWTUOHUJZUAWWKWWPWWTUOWPVCXUTWWCXVAWWJXUTWPWWOUOHUJZUNHULWWCWWOUOWPUNVLXVBWWAUNXVBWPVU
    OUOHUJZWPUVJUOHUJZPWWAVUOUVJUOWPVFXVCVUOXVDWVTVUOUOWPVMUOWPUNVNVJVIVOVIZXVAWPWWSUOHUJZUMWWJWWSUO
    WPWBXVFWWIXVFWPWWRUOHUJZWOLQWWIWWRUOWPWOWTXVGWWHWOXVGWPWWQUOHUJZUMWWHWWQUOWPWBXVHWWGXVHWPWWFUOHU
    JZWPVYQUOHZUJZUAWWGWWFVYQUOWPVCXVIWWFXVKWVLWWEUOWPXBUOWPWOVPZVQVIWAVIWDVIWAVIVQVIVIWAVIVKZWWLWVR
    WPWWKWVQWWCWVKWWJWVPWVKWWCWVIWWAUIUNUNWVJUJUNUUTUIHZUJZUNWVHUIHUJZPWWAUUTWVHUIUNVFXVOVUOXVPWVTUI
    UNEVGUIUNWPVHVJVIVKWCZWWIWVOWWHWVNWOWWGWVMWWFVYTWVLWVLWWEVYSUOVYQVYQWWDVYRVYQUGZBUOSVPZVJVOWVLUG
    ZVQWAWDWAVQWAVOVIWUIWVSWUGWVRUKWPWPWUHUJWPWUFUKHUJZUMWVRWUFUKWPWBXWAWVQXWAWPUYKUJZWPWUEUKHUJZUAW
    VQUVCWUEUKWPVCXWBWVKXWCWVPXWBWPUYNUJZUIHULWVKUVBUKWPUIVLXWDWVIUIXWDWPUYPUJZWPUYRUJZPWVIUUTUVAUKW
    PVFXWEUUTXWFWVHUUTUKWPVMUKWPUIVNVJVIVOVIZXWCWPWUDUKHUJZUMWVPWUDUKWPWBXWHWVOXWHWPWUCUKHUJZWOLQWVO
    WUCUKWPWOWTXWIWVNWOXWIWPWUBUKHUJZUMWVNWUBUKWPWBXWJWVMXWJWPVYTUKHUJZWPWUAUKHUJZUAWVMVYTWUAUKWPVCX
    WKVYTXWLWVLVYTUKWPVMUKWPWOVPZVQVIWAVIWDVIWAVIVQVIWAVIVKZWCVIWAVIVIYMXVJYIUPZWOXQTZUAWOLZWQZWUPUO
    WOYIXQWRZXWROXWQTZUMZOLQZUMZWUPOXWQWSZXXBWUOXXBVXFVYRPZUOHZULZUUDUAZUMZOLQZWUOXXAXXIOXWTXXHXWTUY
    FUNYIUJZPZUNHZULZUUDUAZXXHXWTOXWOWOLTZOXWPWOLZTZUAXXOXWOXWPWOOVRXXPXXNXXRUUDXXPOUNXVJUJZXXKPZUNH
    ULZWOLTZXXNXWOXYAWOOUNXVJYIVDUSXYBOXXTWOLTZUNHULXXNXXTUNWOOVBXYCXXLUNXYCOXXSWOLZTZOXXKWOLTZPXXLX
    XSXXKWOOWHXYEUYFXYFXXKXYEOUNWOJZWOLZTUYFXXSXYGWOOUOUNWOVPZUSUNWOOVTVIXXKWOOVSVJVIVOVIVIXXROWUKWO
    LZTZUUDXWPWUKWOOXWPWOFCJZCLZTWUKXPXYLCWOFCXAZUSFCWOVTVIZUSFWOOVTZVIVQVIZXXNXXGUUDUUDXXNUYFVXTPZU
    NHULZXXGXXLXYRUNUYFUYFXXKVXTVUKBUNSVPZVJVOXXGXYSXXEXYRUOUNUNXXFUJUNVXGUJZUNVYRUOHUJZPXYRVXFVYRUO
    UNVFYUAUYFYUBVXTUOUNOVPZUOUNSVPZVJVIVKWCVIUUDUGZVQVIWAWDWUOXXJWUMXXIWOOOWUNTOWULWOLTZUMXXIWULWOO
    VAYUFXXHYUFOVYTWOLTZXYKUAXXHVYTWUKWOOVRYUGXXGXYKUUDYUGOVYSWOLTZUOHULXXGVYSUOWOOVBYUHXXEUOYUHOVYQ
    WOLZTZOVYRWOLTZPXXEVYQVYRWOOWHYUJVXFYUKVYRUOWOOVTVYRWOOVSVJVIVOVIXYPVQVIWAVIXCZWCVIWAVIVIVJYOWUQ
    YOSYDOLTZSYEOLTZPWUQYDYEOSWHYUMWUJYUNWUPYUMSUVLUOYCUJZUAUOHZUQZOLTZWUJYDYUQOSUNEYCUOURUSYURSUKYU
    PUJZUMZUKHULZUMZOLTZWUJYUQYVBOSUKYUPUTUSYVCSYVAOLTZUMWUJYVAOSVAYVDWUIYVDSYUTOLTZUKHULWUIYUTUKOSV
    BYVEWUGUKYVESYUSOLTZUMWUGYUSOSVAYVFWUFYVFSUVCVYQVWLPZUOHULZWUAUAZUMZWOLQZUMZUAZOLTZWUFYUSYVMOSYU
    SUWHUKYUOUOHUJZUAYVMUVLYUOUOUKVCUWHUVCYVOYVLUXFYVOUKYVHVYQUAZUMZWOLQZUMZUOHZUJZYVLYUOYVSUOUKYUOU
    OVXTUNHZYAUPZSXKTZUASLZWQZAHZUJZYVSYBYWFAUOUNSYAXKWRZVEYWHUOWOYWETZUMZWOLQZUMZAHZUJZYVSYWFYWMAUO
    WOYWEWSZVEYWOUOYWLAHZUJZUMYVSYWLAUOWBYWRYVRYWRUOYWKAHZUJZWOLQYVRYWKAUOWOWTYWTYVQWOYWTUOYWJAHZUJZ
    UMYVQYWJAUOWBYXBYVPYXBUOYVHWYJUAZAHZUJZYVPYWJYXCAUOYWJWOYWCSLTZWOYWDSLTZUAYXCYWCYWDSWOVRYXFYVHYX
    GWYJYXFWOUOYWBUJZVWLPZUOHULZSLTZYVHYWCYXJSWOUOYWBYAVDUSYXKWOYXISLTZUOHULYVHYXIUOSWOVBYXLYVGUOYXL
    WOYXHSLTZWOVWLSLTZPYVGYXHVWLSWOWHYXMVYQYXNVWLYXMWOVYRSLTVYQYXHVYRSWOUNUOSVPZUSUOSWOVTVIVWLSWOVSV
    JVIVOVIVIZYXGWOASJZSLTWYJYWDYXQSWOYWDSXUGTYXQXJXUFCSXUHUSACSVTVIUSASWOVTVIVQVIZVEYXEUOYVHAHZUJZU
    OXUKUJZUAYVPYVHWYJAUOVCYXTYVHYYAVYQYVHAUOVMAUOWOVPZVQVIVIWAVIWDVIWAVIVIVIVEYWAUKYVRUOHZUJZUMYVLY
    VRUOUKWBYYDYVKYYDUKYVQUOHZUJZWOLQYVKYVQUOUKWOWTYYFYVJWOYYFUKYVPUOHZUJZUMYVJYVPUOUKWBYYHYVIYYHUKY
    VHUOHZUJZUKXVJUJZUAYVIYVHVYQUOUKVCYYJYVHYYKWUAYVGUOUKXBUOUKWOVPZVQVIWAVIWDVIWAVIVIVQVIUSYVNVXISY
    VLOLTZUAWUFUVCYVLOSVRVXIUVCYYMWUEVXKYYMSYVKOLTZUMWUEYVKOSVAYYNWUDYYNSYVJOLTZWOLQWUDYVJOSWOXDYYOW
    UCWOYYOSYVIOLTZUMWUCYVIOSVAYYPWUBYYPSYVHOLTZSWUAOLTZUAWUBYVHWUAOSVRYYQVYTYYRWUAYYQSYVGOLTZUOHULV
    YTYVGUOOSVBYYSVYSUOYYSSVYQOLTZSVWLOLTZPVYSVYQVWLOSWHYYTVYQUUUAVYRVYQOSVSUUUASXUBTVYRVWLVXFOSVXHU
    SUOOSVTVIVJVIVOVIZWUAOSVSVQVIWAVIWDVIWAVIVQVIVIWAVIVOVIWAVIVIVIYUNSYWCSXQTZUASLZWQZOLTZWUPYEUUUE
    OSUNSYAXQWRUSUUUFSWOUUUDTZUMZWOLQZUMZOLTZWUPUUUEUUUJOSWOUUUDWSUSUUUKSUUUIOLTZUMWUPUUUIOSVAUUULWU
    OUUULSUUUHOLTZWOLQWUOUUUHOSWOXDUUUMWUMWOUUUMSUUUGOLTZUMWUMUUUGOSVAUUUNWULUUUNSYVHWUKUAZOLTZWULUU
    UGUUUOOSUUUGYXFWOUUUCSLTZUAUUUOYWCUUUCSWOVRYXFYVHUUUQWUKYXPUUUQWOYPSLTWUKUUUCYPSWOUUUCSXYMTYPXPX
    YLCSXYNUSFCSVTVIUSFSWOVTVIVQVIUSUUUPYYQSWUKOLTZUAWULYVHWUKOSVRYYQVYTUUURWUKUUUBWUKOSVSVQVIVIWAVI
    WDVIWAVIVIVIVJVIZWCVIWEWFXEXHXHYHXTUUNYHOXOTZOXSTZPZOLQZXTYFUUVBOYDUUUTYEUUVAYDUVCVYQVXFPZUOHULZ
    WUAUAZUMZWOLQZUMZUAZUMZUKHZULZUMZUUUTYDUXNUIYCUJZUAUIHZUQZUUVNUKEYCUIURZUUVQUOUUVPUJZUMZUOHZULZU
    MZUUVNUOUUVPUTZUUWBUUVMUUWBWVKUUVEWVLUAZUMZWOLQZUMZUAZUMZWPHULZUUVMUUWBWWCYVHWVLUAZUMZWOLQZUMZUA
    ZUMZWPHULZUUWKUUVTUUWQUOWPWPUUWAUJWPUUVSUOHUJZUMUUWQUUVSUOWPWBUUWSUUWPUUWSWPWWPYVSUAZUOHUJZUUWPU
    UVSUUWTUOWPUUVSWXCUOUUVOUIHUJZUAUUWTUXNUUVOUIUOVCWXCWWPUUXBYVSWXIUUXBUOYVHWXJUAZUMZWOLQZUMZUIHUJ
    ZYVSUUVOUUXFUIUOUUVOUIYWGUJZUUXFYBYWFAUIYWIVEUUXHUIYWNUJZUUXFYWFYWMAUIYWPVEUUXIUIYWQUJZUMUUXFYWL
    AUIWBUUXJUUXEUUXJUIYWSUJZWOLQUUXEYWKAUIWOWTUUXKUUXDWOUUXKUIYXAUJZUMUUXDYWJAUIWBUUXLUUXCUUXLUIYXD
    UJZUUXCYWJYXCAUIYXRVEUUXMUIYXSUJZXULUAUUXCYVHWYJAUIVCUUXNYVHXULWXJYVHAUIVMXUMVQVIVIWAVIWDVIWAVIV
    IVIVEUUXGUOUUXEUIHUJZUMYVSUUXEUIUOWBUUXOYVRUUXOUOUUXDUIHUJZWOLQYVRUUXDUIUOWOWTUUXPYVQWOUUXPUOUUX
    CUIHUJZUMYVQUUXCUIUOWBUUXQYVPUUXQUOYVHUIHUJZXURUAYVPYVHWXJUIUOVCUUXRYVHXURVYQYVHUIUOVMXUSVQVIWAV
    IWDVIWAVIVIVQVIVEUUXAXUTWPYVTUJZUAUUWPWWPYVSUOWPVCXUTWWCUUXSUUWOXVEUUXSWPYYCUJZUMUUWOYVRUOWPWBUU
    XTUUWNUUXTWPYYEUJZWOLQUUWNYVQUOWPWOWTUUYAUUWMWOUUYAWPYYGUJZUMUUWMYVPUOWPWBUUYBUUWLUUYBWPYYIUJZXV
    KUAUUWLYVHVYQUOWPVCUUYCYVHXVKWVLYVGUOWPXBXVLVQVIWAVIWDVIWAVIVQVIVIWAVIVKZUUWQUUWJWPUUWPUUWIWWCWV
    KUUWOUUWHXVQUUWNUUWGUUWMUUWFWOUUWLUUWEYVHUUVEWVLWVLYVGUUVDUOVYQVYQVWLVXFXVRVXHVJVOXVTVQWAWDWAVQW
    AVOVIUUVMUUWKUUVKUUWJUKWPWPUUVLUJWPUUVJUKHUJZUMUUWJUUVJUKWPWBUUYEUUWIUUYEXWBWPUUVIUKHUJZUAUUWIUV
    CUUVIUKWPVCXWBWVKUUYFUUWHXWGUUYFWPUUVHUKHUJZUMUUWHUUVHUKWPWBUUYGUUWGUUYGWPUUVGUKHUJZWOLQUUWGUUVG
    UKWPWOWTUUYHUUWFWOUUYHWPUUVFUKHUJZUMUUWFUUVFUKWPWBUUYIUUWEUUYIWPUUVEUKHUJZXWLUAUUWEUUVEWUAUKWPVC
    UUYJUUVEXWLWVLUUVEUKWPVMXWMVQVIWAVIWDVIWAVIVQVIWAVIVKZWCVIWAVIVIUUUTUUVNUUUTOUVLUOXMUJZUAUOHZUQZ
    DLTZUUVNXNUUYNDOUNEXMUOURUSUUYOOUKUUYMUJZUMZUKHULZUMZDLTZUUVNUUYNUUYSDOUKUUYMUTUSUUYTOUUYRDLTZUM
    UUVNUUYRDOVAUVUAUUVMUVUAOUUYQDLTZUKHULUUVMUUYQUKDOVBUVUBUUVKUKUVUBOUUYPDLTZUMUUVKUUYPDOVAUVUCUUV
    JUVUCOUVCVYQUVMPZUOHULZWUAUAZUMZWOLQZUMZUAZDLTZUUVJUUYPUVUJDOUUYPUWHUKUUYLUOHUJZUAUVUJUVLUUYLUOU
    KVCUWHUVCUVULUVUIUXFUVULUKUVUEVYQUAZUMZWOLQZUMZUOHUJZUVUIUUYLUVUPUOUKUUYLUOWXPXIUPZWXRUAOLZWQZAH
    UJZUVUPXLUVUTAUOUNOXIXKWRVEUVVAUOWOUVUSTZUMZWOLQZUMZAHUJZUVUPUVUTUVVEAUOWOUVUSWSVEUVVFUOUVVDAHUJ
    ZUMUVUPUVVDAUOWBUVVGUVUOUVVGUOUVVCAHUJZWOLQUVUOUVVCAUOWOWTUVVHUVUNWOUVVHUOUVVBAHUJZUMUVUNUVVBAUO
    WBUVVIUVUMUVVIUOUVUEWYJUAZAHUJZUVUMUVVBUVVJAUOUVVBWOUVUROLTZWYNUAUVVJUVURWXROWOVRUVVLUVUEWYNWYJU
    VVLWOWYOUVMPZUOHULZOLTZUVUEUVURUVVNOWOUOWXPXIVDUSUVVOWOUVVMOLTZUOHULUVUEUVVMUOOWOVBUVVPUVUDUOUVV
    PWYTWOUVMOLTZPUVUDWYOUVMOWOWHWYTVYQUVVQUVMXUDUVMOWOVSVJVIVOVIVIZXUIVQVIVEUVVKUOUVUEAHUJZYYAUAUVU
    MUVUEWYJAUOVCUVVSUVUEYYAVYQUVUEAUOVMYYBVQVIVIWAVIWDVIWAVIVIVIVEUVUQUKUVUOUOHUJZUMUVUIUVUOUOUKWBU
    VVTUVUHUVVTUKUVUNUOHUJZWOLQUVUHUVUNUOUKWOWTUVWAUVUGWOUVWAUKUVUMUOHUJZUMUVUGUVUMUOUKWBUVWBUVUFUVW
    BUKUVUEUOHUJZYYKUAUVUFUVUEVYQUOUKVCUVWCUVUEYYKWUAUVUDUOUKXBYYLVQVIWAVIWDVIWAVIVIVQVIUSUVUKUXIOUV
    UIDLTZUAUUVJUVCUVUIDOVRUXIUVCUVWDUUVIUXKUVWDOUVUHDLTZUMUUVIUVUHDOVAUVWEUUVHUVWEOUVUGDLTZWOLQUUVH
    UVUGDOWOXDUVWFUUVGWOUVWFOUVUFDLTZUMUUVGUVUFDOVAUVWGUUVFUVWGOUVUEDLTZOWUADLTZUAUUVFUVUEWUADOVRUVW
    HUUVEUVWIWUAUVWHOUVUDDLTZUOHULUUVEUVUDUODOVBUVWJUUVDUOUVWJOVYQDLTZOUVMDLTZPUUVDVYQUVMDOWHUVWKVYQ
    UVWLVXFVYQDOVSUVWLOUXGDLTVXFUVMUXGDOUXHUSUODOVTVIVJVIVOVIZWUADOVSVQVIWAVIWDVIWAVIVQVIVIWAVIVOVIW
    AVIVIVIZWCVIYEUUVEWUKUAZUMZWOLZQZUMZUUVAYEXVJYAUPZXWPUAWOLZWQZUVWSUOWOYAXQWRZUVXBSUVXATZUMZSLQZU
    MZUVWSSUVXAWSZUVXFUVWRUVXFVYRVXFPZUOHZULZYPUAZUMZSLQZUVWRUVXEUVXMSUVXDUVXLUVXDVXTUNYAUJZPZUNHZUL
    ZYPUAZUVXLUVXDSUVWTWOLTZSXXQTZUAUVXSUVWTXWPWOSVRUVXTUVXRUVYAYPUVXTSXXSUVXOPZUNHULZWOLTZUVXRUVWTU
    VYCWOSUNXVJYAVDUSUVYDSUVYBWOLTZUNHULUVXRUVYBUNWOSVBUVYEUVXPUNUVYESXYDTZSUVXOWOLTZPUVXPXXSUVXOWOS
    WHUVYFVXTUVYGUVXOUVYFSXYHTVXTXXSXYGWOSXYIUSUNWOSVTVIUVXOWOSVSVJVIVOVIVIUVYASXYJTZYPXWPWUKWOSXYOU
    SFWOSVTZVIVQVIZUVXRUVXKYPYPUVXRVXTUYFPZUNHULZUVXKUVXPUVYKUNVXTVXTUVXOUYFVYHBUNOVPZVJVOUVXKUVYLUV
    XIUVYKUOUNUNUVXJUJYUBYUAPUVYKVYRVXFUOUNVFYUBVXTYUAUYFYUDYUCVJVIVKWCVIVYNVQVIWAWDUVWRUVXNUVWPUVXM
    WOSSUVWQTSUVWOWOLTZUMUVXMUVWOWOSVAUVYNUVXLUVYNSUUVEWOLTZUVYHUAUVXLUUVEWUKWOSVRUVYOUVXKUVYHYPUVYO
    SUUVDWOLTZUOHULUVXKUUVDUOWOSVBUVYPUVXIUOUVYPSYUITZSVXFWOLTZPUVXIVYQVXFWOSWHUVYQVYRUVYRVXFUOWOSVT
    VXFWOSVSVJVIVOVIUVYIVQVIWAVIXCZWCVIWAVIVIUUVAUVWSUUVAOUVUROXQTZUAOLZWQZDLTZUVWSXRUWUBDOUNOXIXQWR
    USUWUCOWOUWUATZUMZWOLQZUMZDLTZUVWSUWUBUWUGDOWOUWUAWSUSUWUHOUWUFDLTZUMUVWSUWUFDOVAUWUIUVWRUWUIOUW
    UEDLTZWOLQUVWRUWUEDOWOXDUWUJUVWPWOUWUJOUWUDDLTZUMUVWPUWUDDOVAUWUKUVWOUWUKOUVUEWUKUAZDLTZUVWOUWUD
    UWULDOUWUDUVVLWOUVYTOLTZUAUWULUVURUVYTOWOVRUVVLUVUEUWUNWUKUVVRUWUNWOVWJTWUKUVYTUUDOWOUVYTOXYMTUU
    DXPXYLCOXYNUSFCOVTVIUSFOWOVTVIVQVIUSUWUMUVWHOWUKDLTZUAUVWOUVUEWUKDOVRUVWHUUVEUWUOWUKUVWMWUKDOVSV
    QVIVIWAVIWDVIWAVIVIVIZWCVIVJWDXTUUVCOXOXSUHZWCVIWEWFXHUUKXTUULXTUUMUCXTUUGRXTUUKRXTSUUFXTUUARXTV
    WARXTYSYMPZVYOUAUUAXTUWURVYOXTYSYLPZYNUAUWURXTUWUSYNXTYTUWUSYTXTUUBUCYTUWUSYLYSWMWNWIXTYHYNXTXTR
    XTYHRXTUEXTXTXTYHXTUGZXTUUVCYHUWUQUUVBYFOUUUTYDUUVAYEUUUTUUVNYDUVWNUUVNUUVQYDUUVNUUWCUUVQUUVMUUW
    BUUVMUUWRUUWBUUVMUUWKUUWRUUYKUUWJUUWQWPUUWIUUWPWVKWWCUUWHUUWOWWCWVKWWAWVIUNUIUIWWBUJUIVVGUJZUIWV
    TUNHUJZPWVIVUOWVTUNUIVFUWVAUUTUWVBWVHUNUIEVGUNUIWPVHVJVIVKWCZUUWGUUWNUUWFUUWMWOUUWEUUWLUUVEYVHWV
    LWVLUUVDYVGUOVYQVYQVXFVWLXVRVWLVXFVXHWCVJVOXVTVQWAWDWAVQWAVOVIUUWBUUWRUUYDWCVIWAUUVQUUWCUUWDWCVI
    YDUUVQUUVRWCVIVIUUVAUVWSYEUWUPUVWSUVXBYEUVWSUVXGUVXBUVWRUVXFUVWRUVXNUVXFUVYSUVXMUVXESUVXLUVXDUVX
    LUVXSUVXDUVXKUVXRYPYPUVXRUVXKUVXPUVXIUNUOUOUVXQUJYXHUOUVXOUNHUJZPUVXIVXTUVXOUNUOVFYXHVYRUWVDVXFY
    XOUWVDWYOVXFUVXOUYFUNUOUVYMVEXUCVIVJVIVKWCVYNVQUVXDUVXSUVYJWCVIWAWDVIWAUVXBUVXGUVXHWCVIYEUVXBUVX
    CWCVIVIVJWDVIWEWFYHYORYHYNRSYGWGYHYHYOYNYHUGYOWUQYNUUUSWUJYLWUPYMWUJWUTYLWUJWVFWUTWUIWVEWUIWWMWV
    EWUIWVSWWMXWNWVRWWLWPWVQWWKWVKWWCWVPWWJUWVCWVOWWIWVNWWHWOWVMWWGVYTWWFWVLWVLVYSWWEUOVYQVYQVYRWWDX
    VRWWDVYRXVSWCVJVOXVTVQWAWDWAVQWAVOVIWVEWWMXVMWCVIWAWUTWVFWVGWCVIYLWUTWVAWCVIWUPXWRYMWUPXXCXWRWUO
    XXBWUOXXJXXBYULXXIXXAOXXHXWTXXHXXOXWTXXGXXNUUDUUDXXNXXGXXLXXEUNUOUOXXMUJWYOUOXXKUNHUJZPXXEUYFXXK
    UNUOVFWYOVXFUWVEVYRXUCUWVEYXHVYRXXKVXTUNUOXYTVEYXOVIVJVIVKWCYUEVQXWTXXOXYQWCVIWAWDVIWAXWRXXCXXDW
    CVIYMXWRXWSWCVIVJVIWEWFWIWJYSYLYMWKWIVYOXTVYPUCWJYSYMYPWKWIXTXTUUAVWAUWUTUUAVWHVWAYSVWGYPYPYSVXO
    VWGVYMVXOVXSVWGVYLVXRVWFVXRVYCVWFVXQVYBUNVXPVYAVXPVYGVYAVYKVUFUYEVXTVXTUYEVUFUYCVUDUIUOUOUYDUJUO
    XVNUJZUOUYBUIHUJZPVUDUUTUYBUIUOVFUWVFVUBUWVGVUCUIUOEVGUIUOUNVHVJVIVKWCZVYHVQVIWAVOVWFVYCVYFWCVIW
    AVIVIVYNVJVWAVWHVXLWCVIWEWFXEXTXTUUGUUKUWUTUUGUURUUKUUEUUQOUUCUUOUUDUUPUUCUVIUUOUUCUXQUVIVVSUXQU
    YAUVIVVRUXTUVHUXTUYIUVHUXSUYHUNUXRUYGUXRVUGUYGVVQVUFUYEUYFUYFUWVHVUKVQVIWAVOUVHUYIVUAWCVIWAVIVIU
    UOUVIUXLWCVIUUPUUDVVTWCVJWDUUKUURUUSWCVIWEWFXFXG $.
$}

$( q20_52: PM *20.52, Vol. I (1910) p. 204: |- :. E!(ix)(ph x) . <-> : (Eb) : (ix)(ph x) e. alpha . <->_alpha . b e. alpha. Scopes, alpha and b as in *20.51. $)
${
  $d g! m $.
  $d g! ph! $.
  $d g! ps! $.
  $d g! vb $.
  $d g! w! $.
  $d g! x $.
  $d g! x! $.
  $d g! z $.
  $d m ph $.
  $d m ph! $.
  $d m ps! $.
  $d m t $.
  $d m u $.
  $d m vb $.
  $d m w! $.
  $d m x $.
  $d m x! $.
  $d m y $.
  $d m z $.
  $d ph ps! $.
  $d ph t $.
  $d ph u $.
  $d ph v $.
  $d ph vb $.
  $d ph x $.
  $d ph x! $.
  $d ph! ps! $.
  $d ph! vb $.
  $d ph! w! $.
  $d ph! x! $.
  $d ps! v $.
  $d ps! vb $.
  $d ps! w! $.
  $d ps! x! $.
  $d ps! y $.
  $d t u $.
  $d t v $.
  $d t vb $.
  $d t x $.
  $d t y $.
  $d u v $.
  $d u vb $.
  $d u x $.
  $d u y $.
  $d v vb $.
  $d v w! $.
  $d v x $.
  $d v x! $.
  $d v y $.
  $d v z $.
  $d vb w! $.
  $d vb x! $.
  $d vb y $.
  $d vb z $.
  $d w! x! $.
  $d w! z $.
  $d x x! $.
  $d x y $.
  $d x! y $.
  $d x! z $.
  $d y z $.
  q20_52 $p |- ( ( descex ph ) <-> ( ex ( \ vb . ( fiff ( \ ps! . ( desc ph ( \ y . ( cls ( \ ph! . ( y e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) ) ( \ ps! . ( cls ( \ ph! . ( vb e. ph! ) ) ( \ z . ( ps! z ) ) ) ) ) ) ) ) $=
    ( wdescex wapp1 tlam wmem tlam-p1 wcls wdesc wfiff-p1 wex v.m wident wb q14_204 ded-a t2_08
    ded-iff wa wi wap q20_51 t3_27 q9_1 v.x_p wap-p1 v.v v.g_p wall wn wall-p1 df-fiff-p1
    cv-red0 cv-ball01 bt-iff0 cv-bvac0 v.x v.w_p wfiff wex-p1 df-cls cv-red1 df-ex-p1 cv-bneg1
    bt-and1 df-fiff cv-ball10 bt-iff1 cv-bapp0 cv-bapp1 cv-trans cv-bvac1 cv-iff cv-all0 df-mem
    cv-and cv-neg cv-cbv1 cv-ball11 cv-all1 cv-bneg0 bt-and0 cv-refl cv-sym cv-imp cv-mp qsyl
    v.t v.u df-desc df-ex cv-bap0 bt-ident-l cv-cbv0 cv-ball00 bt-ident-r ded-ex ded-iffr qiffI
    )
    EGZEBDHBIZACJCKLAIMDKZXEFCJZCKZLZDKZNZFIZOZXMXDPEAFQAIZMZFIZXDXPOZXDXDXQRZXDAEFSZTXDUAUBXDEAPQAI
    ZMZUCZXMUDXDPXPUEZUCZXMUDYBXFXEPCJZCKZLZDKZNZXMYAYIYBYAYIRZYBABCDEPUFZTXDYAUGUBPXLUEZXMUDYIXMUDP
    XLUHYLYIXMXMYLUIXFUJZUKULHZUKUIHZRZUKIUMZPULHZUCZUNZULKUOZUNZRZUIKUOZYIYLPYMUIXJUJZRZUIKUOZFIUEZ
    UUDXKUUGFPUIXFXJUPUQUUHPUUFFIUEZUIKUOUUDUUFFPUIURUUIUUCUIUUIPYMFIUEZPUUEFIUEZRUUCYMUUEFPUSUUJYMU
    UKUUBYMFPUTUUKPYQFULHZUCZUNZULKUOZUNZFIUEZUUBUUEUUPFPUUEUIVAVBHVAIZXEVCZVBXHUJZUCVBKZVDZDKUJZUUP
    XIUVBDUIVAVBXEXHVEVFUVCUIUIUVAUJZUNZUIKZUOZUNZDKUJZUUPUVBUVHDUIUIUVAVGVFUVIUIUVGDKUJZUNUUPUVGDUI
    VHUVJUUOUVJUIYNUKXEUEZRZUKIUMZUULUCZUNZULKUOZDKUJZUUOUVGUVPDUIUVEUVOUIULULUVFUJULUVDUIKUJZUNUVOU
    VDUIULVHUVRUVNUVRULYOUVKRZUKIUMZFUIHZUCZUIKUJZUVNUVDUWBUIULUVDUIUUSVBKUJZUIUUTVBKUJZUCUWBUUSUUTV
    BUIVIUWDUVTUWEUWAUWDUIUKUURUEZUVKRZUKIUMZVBKUJZUVTUUSUWHVBUIUKUURXEVJVFUWIUIUWGVBKUJZUKIUMUVTUWG
    UKVBUIVKUWJUVSUKUWJUIUWFVBKUJZUIUVKVBKUJZRUVSUWFUVKVBUIVLUWKYOUWLUVKUWKUIUKVBHZVBKUJYOUWFUWMVBUI
    VAUKVBVMVFUKVBUIVNVOUVKVBUIVPVQVOVRVOVOZUWEUIFVBHZVBKUJUWAUUTUWOVBUIUUTVBFCHZCKUJUWOXGUWPCVBFCVS
    VFFCVBVNVOVFFVBUIVNVOVTVOVFUWCULUVTUIKUJZULUWAUIKUJZUCUVNUVTUWAUIULVIUWQUVMUWRUULUWQULUVSUIKUJZU
    KIUMUVMUVSUKUIULVKUWSUVLUKUWSULYOUIKUJZULUVKUIKUJZRUVLYOUVKUIULVLUWTYNUXAUVKUKUIULVNUVKUIULVPVQV
    OVRVOZFUIULVNVTVOVOWAVOWBVFUVQUIUVODKUJZULKUOUUOUVODUIULWCUXCUUNULUXCUIUVNDKUJZUNUUNUVNDUIVHUXDU
    UMUXDUIUVMDKUJZUIUULDKUJZUCUUMUVMUULDUIVIUXEYQUXFUULUXEUIUVLDKUJZUKIUMYQUVLUKDUIVKUXGYPUKUXGUIYN
    DKUJZUIUVKDKUJZRYPYNUVKDUIVLUXHYNUXIYOYNDUIVPUXIUIUKDHZDKUJYOUVKUXJDUIBUKDVMVFUKDUIVNVOVQVOVRVOZ
    UULDUIVPVTVOWAVOWDVOVOWAVOVOVOUQUUQPUUOFIUEZUNUUBUUOFPWEUXLUUAUXLPUUNFIUEZULKUOUUAUUNFPULURUXMYT
    ULUXMPUUMFIUEZUNYTUUMFPWEUXNYSUXNPYQFIUEZPUULFIUEZUCYSYQUULFPWFUXOYQUXPYRYQFPUTFPULVMVTVOWAVOWDV
    OWAVOVOVQVOWDVOVOZUUDYMUIYHUJZRZUIKUOZYIUUCUXSUIYMYMUUBUXRYMWGZUXRUUBUXRUIUUSVBYFUJZUCVBKZVDZDKU
    JZUUBYGUYDDUIVAVBXEYFVEVFUYEUIUIUYCUJZUNZUIKZUOZUNZDKUJZUUBUYDUYJDUIUIUYCVGVFUYKUIUYIDKUJZUNUUBU
    YIDUIVHUYLUUAUYLUIUVMYRUCZUNZULKUOZDKUJZUUAUYIUYODUIUYGUYNUIULULUYHUJULUYFUIKUJZUNUYNUYFUIULVHUY
    QUYMUYQULUVTPUIHZUCZUIKUJZUYMUYFUYSUIULUYFUWDUIUYBVBKUJZUCUYSUUSUYBVBUIVIUWDUVTVUAUYRUWNVUAUIPVB
    HZVBKUJUYRUYBVUBVBUIUYBVBPCHZCKUJVUBYEVUCCVBPCVSVFPCVBVNVOVFPVBUIVNVOVTVOVFUYTUWQULUYRUIKUJZUCUY
    MUVTUYRUIULVIUWQUVMVUDYRUXBPUIULVNVTVOVOWAVOWBVFUYPUIUYNDKUJZULKUOUUAUYNDUIULWCVUEYTULVUEUIUYMDK
    UJZUNYTUYMDUIVHVUFYSVUFUXEUIYRDKUJZUCYSUVMYRDUIVIUXEYQVUGYRUXKYRDUIVPVTVOWAVOWDVOVOWAVOVOVOZWHVQ
    WDYIUXTUIXFYHUPZWHVOVOXMWGZWIWJWKYBYDXMXMXDXDYAYCXDWGYAWLEUEZWLWMQZRZWLIUMZWMPQZUCZUNZWMIZUMZUNZ
    YCYAEWMWLQWMIZVCZWLXTUEZUCWLIZOZVUTWMEXTWLWNZVVEVAVVDUEZUNZVAIUMZUNZVUTVAVVDWOZVVIVUSVVIVUKWLVAQ
    ZRZWLIZUMZVAPQZUCZUNZVAIUMZVUSVVHVVRVAVVGVVQVVGUKEUEZUKVAQZRZUKIZUMZVVPUCZVVQVVGVAVVBWLIUEZVAVVC
    WLIUEZUCVWEVVBVVCWLVAWFVWFVWDVWGVVPVWFVAVAEUEZVAVVAUEZRZVAIZUMZWLIUEZVWDVVBVWLWLVAVAEVVAVJUQVWMV
    AVVTUKWLQZRZUKIUMZWLIUEZVWDVWLVWPWLVAVWJVWOVAUKUKVWKUEUKVWHVAIUEZUKVWIVAIUEZRVWOVWHVWIVAUKUSVWRV
    VTVWSVWNVAUKEWPVWSUKVAWLQZVAIUEVWNVWIVWTVAUKWMVAWLWQUQVAUKWLWQVOVQVOWRUQVWQVAVWOWLIUEZUKIUMVWDVW
    OWLVAUKWSVXAVWBUKVXAVAVVTWLIUEZVAVWNWLIUEZRVWBVVTVWNWLVAUSVXBVVTVXCVWAVVTWLVAUTWLVAUKWTVQVOVRVOV
    OVOVWGVAWLPQZWLIUEVVPVVCVXDWLVAAWLPWQUQWLVAPWQVOVTVOZVWDVVOVVPVVPVVOVWDVVMVWBWLUKUKVVNUEUKVUKWLI
    UEZUKVVLWLIUEZRVWBVUKVVLWLUKUSVXFVVTVXGVWAWLUKEWPWLUKVAWQVQVOWRWHVVPWGZVTVOWAVRVUSVVSVUQVVRWMVAV
    AVURUEVAVUPWMIUEZUNVVRVUPWMVAWEVXIVVQVXIVAVUNWMIUEZVAVUOWMIUEZUCVVQVUNVUOWMVAWFVXJVVOVXKVVPVXJVA
    VUMWMIUEZWLIUMVVOVUMWMVAWLWSVXLVVMWLVXLVAVUKWMIUEZVAVULWMIUEZRVVMVUKVULWMVAUSVXMVUKVXNVVLVUKWMVA
    UTWMVAWLWTVQVOVRVOWMVAPWQVTVOWAVOWRZWHVOWAVOVOYCVUTYCPEVAUKQVAIZVCZUKXNUEZUCUKIZOZFIUEZVUTXOVXTF
    PVAEXNUKWNUQVYAPWMVXSUEZUNZWMIUMZUNZFIUEZVUTVXTVYEFPWMVXSWOUQVYFPVYDFIUEZUNVUTVYDFPWEVYGVUSVYGPV
    YCFIUEZWMIUMVUSVYCFPWMWSVYHVUQWMVYHPVYBFIUEZUNVUQVYBFPWEVYIVUPVYIPVUNWMFQZUCZFIUEZVUPVYBVYKFPVYB
    WMVXQUKIUEZWMVXRUKIUEZUCVYKVXQVXRUKWMWFVYMVUNVYNVYJVYMWMWMEUEZWMVXPUEZRZWMIZUMZUKIUEZVUNVXQVYSUK
    WMWMEVXPVJUQVYTWMVUKWLUKQZRZWLIUMZUKIUEZVUNVYSWUCUKWMVYQWUBWMWLWLVYRUEWLVYOWMIUEZWLVYPWMIUEZRWUB
    VYOVYPWMWLUSWUEVUKWUFWUAWMWLEWPWUFWLWMUKQZWMIUEWUAVYPWUGWMWLVAWMUKWQUQWMWLUKWQVOVQVOWRUQWUDWMWUB
    UKIUEZWLIUMVUNWUBUKWMWLWSWUHVUMWLWUHWMVUKUKIUEZWMWUAUKIUEZRVUMVUKWUAUKWMUSWUIVUKWUJVULVUKUKWMUTU
    KWMWLWTVQVOVRVOVOVOVYNWMUKFQZUKIUEVYJVXRWUKUKWMAUKFWQUQUKWMFWQVOVTVOUQVYLPVUNFIUEZPVYJFIUEZUCVUP
    VUNVYJFPWFWULVUNWUMVUOVUNFPUTFPWMWTVTVOVOWAVOVRVOWAVOVOVOZWHVOVTVUJWIWJXAXDXQXMXRXMXSTXQXMPXLXMU
    AXMYIUCZXQUDXMYLUCZXQUDWUOYAXQYAYIWUOYJWUOYKTXMYIUGXBYCXQUDYAXQUDPXPUHYCYAXQXQYCVUTYAWUNVUTVVEYA
    VUTVVJVVEVUSVVIVUSVVSVVIVXOVVRVVHVAVVQVVGVVQVWEVVGVVOVWDVVPVVPVWDVVOVWBVVMUKWLWLVWCUEWLVVTUKIUEZ
    WLVWAUKIUEZRVVMVVTVWAUKWLUSWUQVUKWURVVLUKWLEWPUKWLVAWQVQVOWRWHVXHVTVVGVWEVXEWHVOWAVRVOWAVVEVVJVV
    KWHVOYAVVEVVFWHVOVOXQWGZWIWJWKWUOWUPXQXQXMXMYIYLVUJYIUUDYLYIUXTUUDVUIUXSUUCUIYMYMUXRUUBUYAVUHVQW
    DVOYLUUDUXQWHVOVTWUSWIWJXAXBXC $.
$}
