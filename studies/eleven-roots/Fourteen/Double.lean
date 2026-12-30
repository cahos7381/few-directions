/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.FullGraph

/-!
# Simultaneous completion for two independent polygon sizes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

variable {A B : Finset ℂ} {F : Form} {h k l m : ℕ} {x y : ℂ}

theorem panel_mono (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ha : h∣l) (hb : k∣m) : panel F h k ⊆ panel F l m := by
  intro u hu
  obtain ⟨hx,v,hy,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨roots_mono hh hl ha hx,v,roots_mono hk hm hb hy,he⟩

/-- Once eight of the original fourteen pairs remain, doubling the two orders
recovers all pairs. If there are only twelve, both missing pairs are axial. -/
theorem Carries.recover (g : Carries F A B) (hg : F.Mixed)
    (ha : Extremal A) (hb : Extremal B)
    (hh : 0 < h) (hk : 0 < k) (hc : 8 ≤ (panel F h k).card) :
    30 ∣ h ∧ 30 ∣ k ∧ panel F (2*h) (2*k) = A ∧
      ((panel F h k = A ∧ (panel F h k).card = 14) ∨
      (panel F h k = core A ∧ (panel F h k).card = 12 ∧ ¬(60∣h ∧ 60∣k))) := by
  have he := g.panel_eq hg ha hb hh hk
  obtain ⟨hd,hf,hw⟩ := g.eight hg ha hb (he ▸ hc : 8 ≤ (restriction F A h k 1 1).card)
  refine ⟨hd,hf,?_,by rw [he];exact hw⟩
  have hh' : 0 < 2*h := by omega
  have hk' : 0 < 2*k := by omega
  have ht := hc.trans (card_le_card
    (panel_mono hh hk hh' hk' (dvd_mul_left h 2) (dvd_mul_left k 2)))
  rw [g.panel_eq hg ha hb hh' hk'] at ht ⊢
  rcases (g.eight hg ha hb ht).2.2 with h₁|h₂
  · exact h₁.1
  exact False.elim (h₂.2.2 ⟨Nat.mul_dvd_mul_left 2 hd,Nat.mul_dvd_mul_left 2 hf⟩)

theorem polygon_eleven (hf : F.Proper) (hg : F.Mixed)
    (hh : 0 < h) (hk : 0 < k) (hc : 11 ≤ (panel F h k).card) :
    30 ∣ h ∧ 30 ∣ k ∧
      ((panel F h k).card = 14 ∨ ((panel F h k).card = 12 ∧ ¬(60∣h ∧ 60∣k))) ∧
      (panel F (2*h) (2*k)).card = 14 ∧
      torsion F = (panel F (2*h) (2*k) : Set ℂ) := by
  have h₁ := Set.ncard_le_ncard (panel_subset F hh hk) (torsion_finite hf hg)
  rw [Set.ncard_coe_finset] at h₁
  obtain ⟨A,B,ha,hb,g,he,_⟩ := full_graph hf hg (hc.trans h₁)
  obtain ⟨hd,hf',hr,hs⟩ := g.recover hg ha hb hh hk (by omega)
  rw [hr]
  exact ⟨hd,hf',hs.imp And.right And.right,ha.1,he⟩

theorem panel_same (F : Form) (h : ℕ) : panel F h h = dom F h := rfl

/-- For orders with a common factor of sixty, the size twelve never occurs. -/
theorem sixty_gap (hf : F.Proper) (hg : F.Mixed) (hh : 0<h) (hk : 0<k)
    (hh' : 60∣h) (hk' : 60∣k) : (panel F h k).card ≤ 10 ∨ (panel F h k).card = 14 := by
  by_cases hc : 11 ≤ (panel F h k).card
  · rcases (polygon_eleven hf hg hh hk hc).2.2.1 with he|he
    · exact .inr he
    exact False.elim (he.2 ⟨hh',hk'⟩)
  exact .inl (by omega)

end Fourteen
