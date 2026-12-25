import PM.WithoutRed.TwoSteps.Match
/-!
  The theorem of Schröder and Bernstein, ✱73·841, ·85 and ·87, from `HU` and `SimF`
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "sim" SimF at simR : q73_841 by (have g := ‹Good _›; obtain ⟨z, hz⟩ := prod_cls g hU κ; exact fun ⟨⟨⟨a, b⟩, k⟩, o⟩ => have m := match_chain (β := β) g (idt_of_sums g hU) o ⟨a, b⟩ k hz; ⟨⟨simG_of g hB, m⟩, simG_of g hB, match_comp g m (Match.symm g (match_rel o))⟩)
beside "sim" SimF at simR : q73_85 by (have g := ‹Good _›; exact fun ⟨⟨o, a⟩, b⟩ => have m := match_sb (β := β) g hU o ⟨a, b⟩; ⟨⟨simG_of g hB, m⟩, simG_of g hB, match_comp g m (Match.symm g (match_rel o))⟩)
beside "sim" SimF at simR : q73_87 by (have g := ‹Good _›; exact fun ⟨⟨⟨o, p⟩, a⟩, b⟩ => ⟨simG_of g hB, match_two g hU o p a b⟩)
