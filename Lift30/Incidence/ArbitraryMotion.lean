/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryClassify
public import Directions.NearMinimum.PoleIso

/-!
# Affine equivalences of wheels and one-point deletions extend to orthogonal maps
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

open Symmetry

variable {h : ℕ} {P Q : Finset ℂ} {p q x : ℂ} {F : PlaneMap}

/-- A dihedral motion of the polygon taking the first pair of poles to the second. -/
structure Motion (h : ℕ) (p q : ℂ) (F : PlaneMap) : Prop where
  form : ∃ u ∈ roots h, (∀ z, F z = u*z) ∨ ∀ z, F z = u*conj z
  pole : F p = q ∨ F p = -q

theorem Valid.conj_pow (v : Valid h p) : (conj p)^h = p^h := by
  have ht := (mem_roots v.pos).mp v.axis
  rw [code,div_pow,div_eq_iff (pow_ne_zero _ (by simpa using v.nz : conj p ≠ 0)),one_mul] at ht
  exact ht.symm

namespace Near
variable (v : Near P h p)
include v

theorem vertices : h ≤ (P ∩ roots h).card + 1 := by
  have hs : roots h \ P ⊆ points h p \ P := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem.mpr (Or.inr (Or.inr (Or.inr hx))),hn⟩
  have := (card_le_card hs).trans v.missing
  have hh := card_sdiff_add_card_inter (roots h) P
  rw [card_roots v.pos,inter_comm] at hh
  omega

theorem either_pole : p ∈ P ∨ -p ∈ P := by
  by_contra! hn
  have ht : p = -p := card_le_one.mp v.missing p
    (mem_sdiff.mpr ⟨mem.mpr (Or.inr (Or.inr (Or.inl rfl))),hn.1⟩) (-p)
    (mem_sdiff.mpr ⟨mem.mpr (Or.inr (Or.inl rfl)),hn.2⟩)
  exact v.nz (neg_eq_self.mp ht.symm)

theorem root_of_unit (hx : x ∈ P) (hu : ‖x‖ = 1) : x ∈ roots h := by
  rcases mem.mp (v.sub hx) with rfl|rfl|rfl|h
  · exact (unit_ne hu rfl).elim
  · exact (v.off ((norm_neg _).symm.trans hu)).elim
  · exact (v.off hu).elim
  exact h

theorem isometry (w : Near Q h q) (hh : 9 ≤ h) (he : P.image F = Q) : PoleIso F := by
  let S := (P ∩ roots h).erase (F.symm 0)
  have hc : 7 ≤ S.card := by
    have := v.vertices
    have hs : (P ∩ roots h).card-1 ≤ S.card := pred_card_le_card_erase
    omega
  apply pole_iso (P:=P.erase (F.symm 0)) (Q:=Q.erase 0) (p:=q)
    (erase_subset_erase _ (show P ∩ roots h ⊆ P from inter_subset_left)) hc
  · exact fun _ hz => v.unit _ (mem_inter.mp (mem_erase.mp hz).2).2
  · intro z hz
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    rcases (mem.mp (w.sub hz)).resolve_left hn with rfl|rfl|h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    exact Or.inr (Or.inr (w.unit _ h))
  rw [image_erase F.injective,he,F.apply_symm_apply]

theorem motion (w : Near Q h q) (hh : 9 ≤ h) (he : P.image F = Q) :
    Motion h p q F := by
  have hi := v.isometry w hh he
  have hn : F 1 ≠ 0 := hi.zero ▸ F.injective.ne one_ne_zero
  have hform : (∀ z, F z = F 1*z) ∨ ∀ z, F z = F 1*conj z := by
    rcases hi.form with h|h
    · exact Or.inl fun z => (congrArg (fun L : PlaneMap => L z) h).trans (rotation_apply hn z)
    exact Or.inr fun z => (congrArg (fun L : PlaneMap => L z) h).trans (reflection_apply hn z)
  have hu : F 1 ∈ roots h := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (P ∩ roots h).card by have := v.vertices;omega)
    obtain ⟨hz,hr⟩ := mem_inter.mp hz
    have ht := w.root_of_unit (show F z ∈ Q by rw [←he];exact mem_image_of_mem _ hz)
      ((hi.norm z).trans (v.unit _ hr))
    rw [mem_roots v.pos] at ht ⊢
    rcases hform with hf|hf
    · rwa [hf,mul_pow,(mem_roots v.pos).mp hr,mul_one] at ht
    rwa [hf,mul_pow,(mem_roots v.pos).mp (Phase.conj_root v.pos hr),mul_one] at ht
  have hf (x) (hx : x ∈ P) (hn : x ≠ 0) (ho : ‖x‖ ≠ 1) : F x = q ∨ F x = -q := by
    have ht := mem_image_of_mem F hx
    rw [he] at ht
    rcases mem.mp (w.sub ht) with e|e|e|e
    · exact (hn (F.injective (e.trans hi.zero.symm))).elim
    · exact Or.inr e
    · exact Or.inl e
    exact (ho ((hi.norm _).symm.trans (w.unit _ e))).elim
  refine ⟨⟨F 1,hu,hform⟩,?_⟩
  rcases v.either_pole with h|h
  · exact hf _ h v.nz v.off
  have ht := hf _ h (neg_ne_zero.mpr v.nz) (by rw [norm_neg];exact v.off)
  rw [hi.neg,neg_eq_iff_eq_neg,neg_inj] at ht
  exact ht.symm

end Near

namespace Motion
variable (g : Motion h p q F)
include g

theorem invariant (v : Valid h p) : p^h = q^h := by
  have he : (F p)^h=q^h := by
    rcases g.pole with h|h
    · rw [h]
    rw [h,v.even.neg_pow]
  obtain ⟨u,hu,hf|hf⟩ := g.form
  · rwa [hf,mul_pow,(mem_roots v.pos).mp hu,one_mul] at he
  rwa [hf,mul_pow,(mem_roots v.pos).mp hu,one_mul,v.conj_pow] at he

theorem full (v : Valid h p) (w : Valid h q) : (points h p).image F = points h q := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
    (by rw [card_image_of_injective _ F.injective,v.size,w.size])
  intro z hz
  obtain ⟨u,hu,hform⟩ := g.form
  have hneg : F (-p) = -F p := by
    rcases hform with hf|hf <;> simp [hf]
  rw [mem] at hz ⊢
  rcases hz with rfl|rfl|rfl|hr
  · left;rcases hform with hf|hf <;> simp [hf]
  · rw [hneg];rcases g.pole with he|he <;> simp [he]
  · rcases g.pole with he|he <;> simp [he]
  refine Or.inr (Or.inr (Or.inr ?_))
  rcases hform with hf|hf
  · rw [hf];exact mul_mem_roots v.pos hu hr
  rw [hf];exact mul_mem_roots v.pos hu (Phase.conj_root v.pos hr)

theorem image_iff (v : Near P h p) (w : Near Q h q) :
    P.image F = Q ↔ (points h p \ P).image F = points h q \ Q := by
  rw [image_sdiff _ _ F.injective,g.full v.toValid w.toValid]
  refine ⟨fun he => by rw [he],fun he => ?_⟩
  have hs : P.image F ⊆ points h q := by
    rw [← g.full v.toValid w.toValid]
    exact image_mono _ v.sub
  exact (Finset.sdiff_sdiff_eq_self hs).symm.trans
    ((congrArg (fun s => points h q \ s) he).trans (Finset.sdiff_sdiff_eq_self w.sub))

end Motion


end Wheel

end Directions.BandGap.Lift

