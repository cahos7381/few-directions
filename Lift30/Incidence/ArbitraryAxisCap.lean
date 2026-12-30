/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryShift

/-!
# Admissible deletions on the five-point diameter
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {h B : ℕ} {P : Finset ℂ} {p u : ℂ}

/-- The five potential points on a diameter containing both poles. -/
def axisFive (p u : ℂ) : Finset ℂ := insert 0 (Trim.figure {u,-u} p)

theorem axisFive_mem {x : ℂ} :
    x ∈ axisFive p u ↔ x = 0 ∨ x = -p ∨ x = p ∨ x = u ∨ x = -u := by
  rw [axisFive,mem_insert,Trim.mem,mem_insert,mem_singleton]

namespace Valid
variable (v : Valid h p)
include v

theorem axisFive_sub (hu : u ∈ roots h) : axisFive p u ⊆ points h p := by
  intro x hx
  rw [axisFive_mem] at hx
  rw [mem]
  exact hx.imp id fun h => h.imp id fun h => h.imp id fun h => by
    rcases h with rfl|rfl
    · exact hu
    exact Moving.neg_root v.pos v.even hu

theorem axisFive_size (hu : u ∈ roots h) : (axisFive p u).card = 5 := by
  have hr : Phase.UnitSet {u,-u} := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [v.unit _ hu]
  have hn : u ≠ -u := fun e => unit_ne (v.unit _ hu) (neg_eq_self.mp e.symm)
  have h0 : 0 ∉ Trim.figure {u,-u} p := by
    intro h
    rcases Trim.mem.mp h with h|h|h
    · exact neg_ne_zero.mpr v.nz h.symm
    · exact v.nz h.symm
    exact unit_ne (hr _ h) rfl
  rw [axisFive,card_insert_of_notMem h0,Trim.size hr v.nz v.off]
  simp [hn]

theorem large_line {Y : Finset ℂ} (_hu : u ∈ roots h) (hc : u^2 = code p)
    (hs : Y ⊆ points h p) (he : Collinear ℝ (Y : Set ℂ)) (hl : 3 < Y.card) :
    Y ⊆ axisFive p u := by
  have hh : (Y ∩ roots h).card ≤ 2 :=
    (LineBound.of_general v.unit.general) _ inter_subset_right
      (he.subset (coe_subset.mpr inter_subset_left))
  have hn := card_sdiff_add_card_inter Y (roots h)
  have hp : p = code p * conj p := (div_mul_cancel₀ p (by simpa using v.nz : conj p ≠ 0)).symm
  have ht (t : ℂ) (ht : t ∈ Y \ roots h) : t = code p * conj t := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    rcases mem.mp (hs ht) with rfl|rfl|rfl|h
    · simp
    · rw [map_neg,mul_neg,hp.symm]
    · exact hp
    exact (hn h).elim
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (Y \ roots h).card by omega)
  intro z hz
  rw [axisFive_mem]
  rcases mem.mp (hs hz) with h|h|h|hz'
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  have hnz : x ≠ z := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hz')
  have hs' : Collinear ℝ ({x,y,z} : Set ℂ) := by
    apply he.subset
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hy).1
    exact hz
  have he' : code z = code p :=
    (div_eq_iff (by simpa using unit_ne (v.unit _ hz') : conj z ≠ 0)).mpr
      (along (ht x hx) (ht y hy) hxy hnz hs')
  rw [code_unit (v.unit _ hz'),←hc] at he'
  exact Or.inr (Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp he')))

end Valid

namespace Near
variable (v : Near P h p)
include v

theorem axis_cap (hb : LineBound P B) (hu : u ∈ roots h) (hc : u^2 = code p) :
    (P ∩ axisFive p u).card ≤ B := by
  refine hb.by_code (p:=0) (d:=code p) inter_subset_left ?_
  intro x hx hn
  rw [sub_zero]
  have hm := axisFive_mem.mp (mem_inter.mp hx).2
  rcases hm.resolve_left hn with rfl|rfl|rfl|rfl <;> simp [code_unit (v.unit _ hu),hc]

theorem axis_min (hb : LineBound P B) (hu : u ∈ roots h) (hc : u^2 = code p) :
    4+P.card%2 ≤ B := by
  have ht := v.axis_cap hb hu hc
  have hs := card_le_card (union_subset v.sub (v.axisFive_sub hu))
  have hi := card_union_add_card_inter P (axisFive p u)
  rw [v.axisFive_size hu] at hi
  rw [v.size] at hs
  have := v.size_eq
  omega

theorem axis_four (hu : u ∈ roots h) (hc : u^2 = code p) :
    LineBound P 4 ↔ ∃ x ∈ axisFive p u, x ∉ P := by
  constructor
  · intro hb
    apply not_subset.mp
    intro hs
    have ht := v.axis_cap hb hu hc
    rw [inter_eq_right.mpr hs,v.axisFive_size hu] at ht
    omega
  rintro ⟨x,hx,hn⟩ Y hs he
  by_contra! hl
  have ht := v.large_line hu hc (hs.trans v.sub) he (by omega)
  have hh := card_le_card (insert_subset hx ht)
  rw [card_insert_of_notMem (fun h => hn (hs h)),v.axisFive_size hu] at hh
  omega

theorem shifted (hb : LineBound P B) (hc : ¬4+P.card%2 ≤ B) :
    ∃ u r : ℂ, p = u*r ∧ Shift.Row h u r := by
  let u := ‖p‖⁻¹ • p
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖p‖⁻¹ • p from rfl,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.nz)]
  have he : u^2 = code p := (code_unit hu).symm.trans
    (code_smul p (inv_ne_zero (norm_ne_zero_iff.mpr v.nz)))
  have ht : u^h = -1 := by
    apply sq_eq_one_iff.mp (show (u^h)^2 = 1 by
      rw [←pow_mul,Nat.mul_comm,pow_mul,he];exact (mem_roots v.pos).mp v.axis) |>.resolve_left
    intro e
    exact hc (v.axis_min hb ((mem_roots v.pos).mpr e) he)
  have hp : p = u * (‖p‖ : ℂ) := by
    rw [show u = ‖p‖⁻¹ • p from rfl,Complex.real_smul,ofReal_inv]
    have hn : (‖p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.nz)
    field_simp
  refine ⟨u,‖p‖,hp,v.pos,v.even,hu,ht,conj_ofReal _,ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr v.nz),?_⟩
  rw [norm_real,norm_norm]
  exact v.off

end Near


end Wheel

end Directions.BandGap.Lift

