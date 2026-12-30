/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpCenter
public import Directions.Occupancy.ConicPull

/-!
# Two opposite tangent intersections together with the centre

The regular even polygon may lose one vertex. The directions of its
chords and of the two fans are preserved by that deletion.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {P A : Finset ℂ} {n h : ℕ} {p : ℂ}

theorem polygon_codes (hv : Twin.Valid h p) (ha : A ⊆ roots h) (hl : h ≤ A.card+1)
    (hs : OneLayer A h) : codes (Trim.figure A p) = codes (Twin.config h p) := by
  have hb : Trim.both A = roots h := by
    apply Subset.antisymm (Trim.double hv.pos hv.even ha)
    intro x hx
    rw [Trim.mem_both]
    by_contra! hn
    have he := unit_ne (roots_unit hv.pos hx)
    have hm : x ∉ insert (-x) A := fun h =>
      (mem_insert.mp h).elim (fun e => he (neg_eq_self.mp e.symm)) hn.1
    have hc := card_le_card (insert_subset hx (insert_subset (hv.neg hx) ha))
    rw [card_insert_of_notMem hm,card_insert_of_notMem hn.2,card_roots hv.pos] at hc
    omega
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hv.pos (ha hx)
  rw [Trim.directions hu hv.nz hv.off,Trim.old hv.pos hv.even hs,hb,hv.codes_eq,
    insert_eq_of_mem (mem_union_left _ hv.axis)]

theorem twin_symmetric (hv : Twin.Valid h p) : SymmetricAtZero (Twin.config h p) := by
  intro x hx
  rw [Twin.mem] at hx ⊢
  rcases hx with rfl | rfl | hx
  · right; left; exact neg_neg _
  · exact Or.inl rfl
  exact Or.inr (Or.inr (hv.neg hx))

theorem twin_nonzero (hv : Twin.Valid h p) : 0 ∉ Twin.config h p := by
  intro hx
  rcases Twin.mem.mp hx with h|h|h
  · exact (neg_ne_zero.mpr hv.nz) h.symm
  · exact hv.nz h.symm
  exact unit_ne (roots_unit hv.pos h) rfl

theorem twin_biggest (hv : Twin.Valid h p) (ha : A ⊆ roots h) (hl : 8 ≤ A.card)
    (hp : P = insert 0 (Trim.figure A p)) {Y : Finset ℂ} (hy : Y ⊆ P) (hh : A.card ≤ Y.card)
    (hc : OnConic Y) : Y = A := by
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hv.pos (ha hx)
  have hb : Y \ A ⊆ {0,-p,p} := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have ht := hy hx
    simp only [hp,Trim.figure,mem_insert,mem_singleton,hn,or_false] at ht ⊢
    exact ht
  have hk : (Y \ A).card ≤ 3 := (card_le_card hb).trans (by
    exact (card_insert_le ..).trans (by have := card_insert_le (-p) {p};simp_all only [card_singleton];omega))
  have he := card_sdiff_add_card_inter Y A
  have hθ := circle_determines (show 5 ≤ (Y ∩ A).card by omega) hu hc
  apply eq_of_subset_of_card_le _ hh
  intro x hx
  have hz := hy hx
  rw [hp,mem_insert,Trim.mem] at hz
  rcases hz with rfl|rfl|rfl|hz
  · exact (unit_ne (hθ _ hx) rfl).elim
  · exact (hv.off (by rw [← norm_neg];exact hθ _ hx)).elim
  · exact (hv.off (hθ _ hx)).elim
  exact hz

theorem tangent_model (hn : 11 ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ LineBound P 3 ∧ (lines P).card+6+2*(n%2)=2*n ∧
      A ⊆ P ∧ A.card+3=n ∧ OnConic A ∧
      ∀ Y ⊆ P, A.card ≤ Y.card → OnConic Y → Y = A := by
  let h := n-2-n%2
  have hh : 0 < h := by unfold h;omega
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  have hl : 8 ≤ h := by unfold h;omega
  let u := Twin.pole h 1
  have hv : Twin.Valid h u := Twin.Admissible.valid (h := h) (r := 1)
    ⟨⟨by decide,by omega⟩,he,by decide,by omega⟩
  obtain ⟨A,hr,hc⟩ := exists_subset_card_eq (show n-3 ≤ (roots h).card by rw [card_roots hh];unfold h;omega)
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh (hr hx)
  have hs := Trim.parent u hr
  have hg := hv.general.mono hs
  have ht := Trim.size hu hv.nz hv.off
  have hx := OneLayer.of_dense hh hr (by unfold h;omega)
  have hd := polygon_codes hv hr (by unfold h;omega) hx
  have hm := center_lines (twin_symmetric hv) (twin_nonzero hv) hs hd
  have hz : 0 ∉ Trim.figure A u := fun h => twin_nonzero hv (hs h)
  refine ⟨insert 0 (Trim.figure A u),A,?_,(LineBound.of_general hg).insert_point 0,?_,
    (Trim.sub ..).trans (subset_insert ..),by omega,circle hu,?_⟩
  · rw [card_insert_of_notMem hz]
    omega
  · have hj := hv.direction_count
    rw [hv.card] at hj
    unfold h at *
    omega
  exact fun Y hy hh hq => twin_biggest hv hr (by omega) rfl hy hh hq

theorem nonellipse (hp : ∀ Y ⊆ P, OnConic Y → Y.card+3 ≤ P.card) :
    ¬ EllipseOrCentre P := by
  rintro ⟨F,h⟩
  let A := P.erase (F.symm 0)
  have hu : ∀ z ∈ A.image F, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    exact (h x hx).resolve_left (fun e => hn (F.injective (e.trans (F.apply_symm_apply _).symm)))
  have hc := (circle hu).image_affine F.symm
  rw [image_affine_symm] at hc
  have ht := hp A (erase_subset ..) hc
  unfold A at ht
  rw [card_erase_eq_ite] at ht
  split at ht <;> omega

theorem tangent (hn : 11 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ LineBound P 3 ∧ (lines P).card+6+2*(n%2)=2*n ∧
      (∀ Y ⊆ P, OnConic Y → Y.card+3 ≤ n) ∧ ¬ EllipseOrCentre P := by
  obtain ⟨P,A,hp,hl,hm,_,ha,_,hu⟩ := tangent_model hn
  have hc (Y) (hy : Y ⊆ P) (hq : OnConic Y) : Y.card+3 ≤ n := by
    by_contra! hh
    rw [hu Y hy (by omega) hq] at hh
    omega
  exact ⟨P,hp,hl,hm,hc,nonellipse (hp.symm ▸ hc)⟩

theorem eight (hn : 11 ≤ n) (ho : Odd n) :
    ∃ P : Finset ℂ, P.card = n ∧ LineBound P 3 ∧ (lines P).card+8=2*n ∧
      (∀ Y ⊆ P, OnConic Y → Y.card+3 ≤ n) ∧ ¬ EllipseOrCentre P := by
  obtain ⟨P,hp,hb,hm,hc,he⟩ := tangent hn
  rw [Nat.odd_iff] at ho
  exact ⟨P,hp,hb,by omega,hc,he⟩

end Directions.BandGap.Lift.CapSharp

