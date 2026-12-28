module

public import Directions.Reduction.MiddleOwner

/-!
# Every deleted board assigns each cut to the same direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem Sharp.three (H : Sharp P h) (hs : s<2*h)
    (ha : a∈P) (hb : b∈P) (hc : c∈P) (h₁ : slot P s a + 1=h) (h₂ : slot P s b=h)
    (h₃ : slot P s c = h+1) :
    tick P a b = tick P a c ∧ tick P a b = tick P b c := by
  have hp := H.owner hc hs (H.pair_high hc ha hb h₁ h₂ (by omega))
  have hq := H.owner hb hs (H.pair_mid hb ha hc h₁ h₃ h₂)
  have hr := H.owner ha hs (H.pair_low ha hb hc h₂ h₃ (by omega))
  have h := H.two (s:=s) (i:=tick P a b) (j:=tick P a c) (k:=tick P b c)
    ⟨hp.1,c,hc,hp.2⟩ ⟨hq.1,b,hb,hq.2⟩ ⟨hr.1,a,ha,hr.2⟩
  have hab : a≠b := ne_of_apply_ne (slot P s) (by omega)
  have hac : a≠c := ne_of_apply_ne (slot P s) (by omega)
  have hbc : b≠c := ne_of_apply_ne (slot P s) (by omega)
  rcases h with h|h|h
  · exact ⟨h,(H.proj.join (i:=tick P a b) ⟨ha,hb,hab,rfl⟩ ⟨ha,hc,hac,h.symm⟩ hbc).at_tick.symm⟩
  · exact ⟨(H.proj.join (Edge.flip (show Edge P (tick P a b) a b from ⟨ha,hb,hab,rfl⟩))
      ⟨hb,hc,hbc,h.symm⟩ hac).at_tick.symm,h⟩
  have he := H.proj.join (Edge.flip (show Edge P (tick P a c) a c from ⟨ha,hc,hac,rfl⟩))
    (Edge.flip (show Edge P (tick P a c) b c from ⟨hb,hc,hbc,h.symm⟩)) hab
  exact ⟨he.at_tick,he.at_tick.trans h⟩

theorem Sharp.common (H : Sharp P h) (hs : s<2*h) :
    ∃ i<2*h, ∀ p∈P, s ∈ tiles (P.erase p) h i := by
  have hh := H.size
  have ht := H.pos
  obtain ⟨a,ha,h₁⟩ := (H.proj.board s).get (show h-1<P.card by omega)
  obtain ⟨b,hb,h₂⟩ := (H.proj.board s).get (show h<P.card by omega)
  obtain ⟨c,hc,h₃⟩ := (H.proj.board s).get (show h+1<P.card by omega)
  have h₁' : slot P s a + 1 = h := by omega
  obtain ⟨hu,hv⟩ := H.three hs ha hb hc h₁' h₂ h₃
  refine ⟨tick P a b,(H.owner hc hs (H.pair_high hc ha hb h₁' h₂ (by omega))).1,fun p hp => ?_⟩
  rcases lt_trichotomy (slot P s p) h with h|h|h
  · rw [hv]
    exact (H.owner hp hs (H.pair_low hp hb hc h₂ h₃ h)).2
  · rw [hu]
    exact (H.owner hp hs (H.pair_mid hp ha hc h₁' h₃ h)).2
  exact (H.owner hp hs (H.pair_high hp ha hb h₁' h₂ h)).2

theorem Sharp.tile_eq (H : Sharp P h) (hp : p∈P) (hq : q∈P) (hi : i<2*h) :
    tiles (P.erase p) h i = tiles (P.erase q) h i := by
  have aux (a b : ℂ) (ha : a∈P) (hb : b∈P) :
      tiles (P.erase a) h i ⊆ tiles (P.erase b) h i := by
    intro s hs
    obtain ⟨j,hj,ht⟩ := H.common (mem_range.mp ((H.full ha).sub _ hs))
    rw [(H.full ha).unique hi hj hs (ht a ha)]
    exact ht b hb
  exact Subset.antisymm (aux _ _ hp hq) (aux _ _ hq hp)

theorem Sharp.amount_eq (H : Sharp P h) (hp : p∈P) (hq : q∈P) (hi : i<2*h) :
    amount (P.erase p) h i = amount (P.erase q) h i := by
  have hh := congrArg Finset.card (H.tile_eq hp hq hi)
  rw [(H.full hp).card,(H.full hq).card] at hh
  omega

end Median

end Directions
