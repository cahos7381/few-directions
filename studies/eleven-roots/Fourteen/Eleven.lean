/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Unpaired
public import Fourteen.Paired
public import Fourteen.Carrier

/-!
# The global gap and the unique completion from eleven inputs
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion
variable {F : Form} {A B : Finset ℂ} {h k : ℕ}

/-- For a single finite group the only large counts are twelve and fourteen.
In the exceptional count of twelve the two missing pairs appear on doubling. -/
theorem double_eleven (hf : F.Proper) (hg : F.Mixed) (hh : 0 < h)
    (hc : 11 ≤ (dom F h).card) :
    ((dom F h).card = 12 ∨ (dom F h).card = 14) ∧ (dom F (2*h)).card = 14 := by
  by_cases ha : ∀ x ∈ dom F h, ¬ F.Holds (-x) (-value F x)
  · exact ⟨Or.inl (unpaired_count hf hg hh hc ha),unpaired hf hg hh hc ha⟩
  push Not at ha
  obtain ⟨u,hu,he⟩ := ha
  have hp := paired hf hg hh hc hu he
  have hn := card_le_card (dom_mono (F:=F) hh (show 0 < 2*h by omega) (dvd_mul_left h 2))
  have ht := fourteen (graph_sample (h:=2*h) hf hg) (by omega)
  exact ⟨Or.inr hp,by omega⟩

theorem extremal_from_eleven (hf : F.Proper) (hg : F.Mixed)
    (hc : 11 ≤ (torsion F).ncard) :
    ∃ A : Finset ℂ, Extremal A ∧ torsion F = (A : Set ℂ) := by
  obtain ⟨h,hh,he⟩ := realized hf hg
  rw [he,Set.ncard_coe_finset] at hc
  have hd := (double_eleven hf hg hh hc).2
  have hp : 0 < 2*h := by omega
  exact ⟨_,extremal_domain hf hg hp hd,
    realization hp (filter_subset ..) hd hf hg (fun _ hx => (mem_filter.mp hx).2)⟩

theorem eleven (hf : F.Proper) (hg : F.Mixed) :
    (torsion F).ncard ≤ 10 ∨ (torsion F).ncard = 14 := by
  by_cases hc : 11 ≤ (torsion F).ncard
  · obtain ⟨_,ha,he⟩ := extremal_from_eleven hf hg hc
    exact Or.inr (by rw [he,Set.ncard_coe_finset,ha.1])
  exact Or.inl (by omega)

/-- Nonmonomial witnesses for eleven or more inputs may differ. Their full
torsion source sets agree and are the unique extremal completion. -/
theorem completion_iff (hc : 11 ≤ A.card) :
    (∃ F : Form, F.Proper ∧ F.Mixed ∧ (A : Set ℂ) ⊆ torsion F) ↔
      ∃! B, Extremal B ∧ A ⊆ B := by
  constructor
  · rintro ⟨F,hf,hg,hs⟩
    have hm := Set.ncard_le_ncard hs (torsion_finite hf hg)
    rw [Set.ncard_coe_finset] at hm
    obtain ⟨B,hb,he⟩ := extremal_from_eleven hf hg (hc.trans hm)
    rw [he] at hs
    have ht := coe_subset.mp hs
    exact ⟨B,⟨hb,ht⟩,fun _ h => ten_unique h.1 hb h.2 ht (by omega)⟩
  rintro ⟨B,⟨⟨_,F,hf,hg,he⟩,hs⟩,_⟩
  exact ⟨F,hf,hg,he ▸ coe_subset.mpr hs⟩

theorem projective_eleven {a b c d : ℂ} (hdet : a*d ≠ b*c)
    (hd : a ≠ 0 ∨ d ≠ 0) (ho : b ≠ 0 ∨ c ≠ 0) :
    let S := {z : ℂ | (∃ h : ℕ, 0 < h ∧ z^h = 1) ∧
      ∃ w : ℂ, (∃ k : ℕ, 0 < k ∧ w^k = 1) ∧ (c*z+d)*w = a*z+b}
    S.Finite ∧ (S.ncard ≤ 10 ∨ S.ncard = 14) := by
  let F : Form := ⟨c,d,a,b⟩
  have hf : F.Proper := by
    change c*b ≠ d*a
    rw [mul_comm c,mul_comm d]
    exact Ne.symm hdet
  have hg : F.Mixed := ⟨ho.symm,hd.symm⟩
  exact ⟨torsion_finite hf hg,eleven hf hg⟩

end Fourteen
