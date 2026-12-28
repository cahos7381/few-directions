module

public import Directions.NearMinimum.PairedCut

/-!
# Removing points while keeping the four tangent contacts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trim

open Chord Moving

variable {A B X Y Z : Finset ℂ} {p t u x : ℂ} {h k l i f b : ℕ}

def arcs (h : ℕ) (p : ℂ) := both (cap (roots h) p)
def ends (t u : ℂ) := both {t,u}

theorem arcs_eq (hh : 0 < h) (he : Even h) :
    arcs h p = cap (roots h) p ∪ cap (roots h) (-p) := by
  rw [neg_cap hh he];rfl

theorem arcs_size (a : Focus (roots h) p l) (hh : 0 < h) (he : Even h) :
    (arcs h p).card = 2*l := by
  rw [arcs_eq hh he,card_union_of_disjoint (show Disjoint (cap (roots h) p)
    (cap (roots h) (-p)) from Twin.arcs_disjoint h p),a.count,(a.opposite hh he).count,two_mul]

theorem one_side (hh : 0 < h) (he : Even h) : separate (cap (roots h) p) := by
  intro x hx hn
  have hm : x ∈ cap (roots h) (-p) := by
    rw [neg_cap hh he]
    exact mem_image.mpr ⟨_,hn,neg_neg _⟩
  exact disjoint_left.mp (Twin.arcs_disjoint h p) hx hm

theorem end_clear (hh : 0 < h) (he : Even h) (ht : t ∈ roots h) (hc : Touch p t) :
    t ∉ arcs h p := by
  rw [arcs_eq hh he]
  intro hm
  have hr := (contact (roots_unit hh ht)).mp hc
  rcases mem_union.mp hm with h|h
  · exact (mem_cap.mp h).2.ne hr.symm
  have := (mem_cap.mp h).2
  rw [map_neg,mul_neg,neg_re,hr] at this
  linarith

theorem ends_disjoint (hh : 0 < h) (he : Even h) (ht : t ∈ roots h) (hu : u ∈ roots h)
    (ht' : Touch p t) (hu' : Touch p u) : Disjoint (ends t u) (arcs h p) := by
  have h₁ := end_clear hh he ht ht'
  have h₂ := end_clear hh he hu hu'
  apply disjoint_left.mpr
  intro x hx
  have hm : -x ∈ arcs h p ↔ x ∈ arcs h p := symmetric .. 
  rw [ends,mem_both,mem_insert,mem_singleton,mem_insert,mem_singleton] at hx
  rcases hx with (rfl|rfl)|(h|h)
  · exact h₁
  · exact h₂
  · rw [←hm,h];exact h₁
  rw [←hm,h];exact h₂

structure Retained (h : ℕ) (p : ℂ) (A : Finset ℂ) (k : ℕ) : Prop where
  sub : A ⊆ roots h
  count : (A ∩ arcs h p).card = k
  endpoints : ∃ t ∈ A, ∃ u ∈ A, t ≠ u ∧ Touch p t ∧ Touch p u ∧ -t ∈ A ∧ -u ∈ A

theorem parts (hh : 0 < h) (he : Even h) (hx : X ⊆ cap (roots h) p) (hz : Z ⊆ X)
    (hy : Y ⊆ roots h \ (ends t u ∪ arcs h p)) (hs : separate Y) :
    X ∪ Y ⊆ roots h ∧ Z ⊆ X ∪ Y ∧ separate (X ∪ Y) ∧
      Disjoint X Y ∧ X ∪ negs Z ⊆ arcs h p ∧ Disjoint Y (arcs h p) := by
  have hx' : X ⊆ arcs h p := hx.trans subset_union_left
  have hx₁ : X ⊆ roots h := hx.trans (filter_subset ..)
  have hd : Disjoint Y (arcs h p) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hy h)).2 (mem_union_right _ h')
  have hsep := (one_side (p := p) hh he).mono hx
  refine ⟨union_subset hx₁ (hy.trans sdiff_subset),hz.trans subset_union_left,
    hsep.disjoint_union hs ?_,disjoint_of_subset_left hx' hd.symm,union_subset hx' ?_,hd⟩
  · exact fun x h h' => disjoint_left.mp hd h' ((symmetric ..).mpr (hx' h))
  intro x h
  exact (symmetric ..).mp (hx' (hz (mem_negs.mp h)))


theorem retained_cut (a : Focus (roots h) p l) (hh : 0 < h) (he : Even h)
    (ht : t ∈ roots h) (hu : u ∈ roots h) (hn : t ≠ u)
    (ht' : Touch p t) (hu' : Touch p u)
    (hx : X ⊆ cap (roots h) p) (hz : Z ⊆ X)
    (hy : Y ⊆ roots h \ (ends t u ∪ arcs h p)) (hs : separate Y)
    (hk : k + X.card + Z.card = 2*l) :
    Retained h p (cut h (X ∪ Y) Z) k ∧
    (cut h (X ∪ Y) Z).card + (X.card+Y.card+Z.card) = h ∧
    (roots h \ both (cut h (X ∪ Y) Z)).card = 2*Z.card := by
  obtain ⟨hx₁,hz₁,hsep,hdis,hin,hout⟩ := parts hh he hx hz hy hs
  have hd := ends_disjoint hh he ht hu ht' hu'
  have hsize := cut_size hh he hx₁ hz₁ hsep
  rw [card_union_of_disjoint hdis] at hsize
  have hends : ends t u ⊆ cut h (X ∪ Y) Z := by
    have eh := double hh he (insert_subset ht (singleton_subset_iff.mpr hu))
    intro x he'
    apply mem_sdiff.mpr
    refine ⟨eh he',?_⟩
    intro hm
    rcases mem_union.mp hm with hm|hm
    · rcases mem_union.mp hm with h|h
      · exact disjoint_left.mp hd he' (hin (mem_union_left _ h))
      exact (mem_sdiff.mp (hy h)).2 (mem_union_left _ he')
    exact disjoint_left.mp hd he' (hin (mem_union_right _ hm))
  have hm : t ∈ ends t u := mem_both.mpr (Or.inl (by simp))
  have hm' : u ∈ ends t u := mem_both.mpr (Or.inl (by simp))
  refine ⟨⟨sdiff_subset,?_,t,hends hm,u,hends hm',hn,ht',hu',
    hends ((symmetric ..).mpr hm),hends ((symmetric ..).mpr hm')⟩,hsize,?_⟩
  · have hsub : arcs h p ⊆ roots h := double hh he (filter_subset ..)
    have heq : cut h (X ∪ Y) Z ∩ arcs h p = arcs h p \ (X ∪ negs Z) := by
      ext x
      have hh : x ∈ arcs h p → x ∈ roots h := fun h => hsub h
      have hd : x ∈ Y → x ∉ arcs h p := fun h => disjoint_left.mp hout h
      simp only [cut,mem_inter,mem_sdiff,mem_union]
      tauto
    have hz' := ((one_side hh he).mono hx).disjoint hz
    rw [heq,card_sdiff_of_subset hin,arcs_size a hh he,card_union_of_disjoint hz',negs_size]
    omega
  rw [cut_miss hh he hx₁ hz₁ hsep,(hsep.mono hz₁).size]

theorem choose (a : Focus (roots h) p l) (hh : 0 < h) (he : Even h)
    (hi : i ≤ l) (hb : b ≤ i) (hf : 2*l+4+2*f ≤ h) (hk : k+i+b = 2*l) :
    ∃ A, Retained h p A k ∧ A.card+(i+f+b) = h ∧ (roots h \ both A).card = 2*b := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  obtain ⟨X,hx,hc⟩ := exists_subset_card_eq (show i ≤ (cap (roots h) p).card by rwa [a.count])
  obtain ⟨Z,hz,hcz⟩ := exists_subset_card_eq (show b ≤ X.card by omega)
  let E := roots h \ (ends t u ∪ arcs h p)
  have he' : 0 ∉ E := by
    intro h
    have := roots_unit hh (mem_sdiff.mp h).1
    simp at this
  have hE : 2*f ≤ E.card := by
    have hU : (ends t u).card ≤ 4 := by
      unfold ends both
      have h := card_union_le ({t,u} : Finset ℂ) (negs {t,u})
      rw [negs_size,card_pair hn] at h
      exact h
    have hb := card_union_le (ends t u) (arcs h p)
    rw [arcs_size a hh he] at hb
    have ht := card_sdiff_add_card_inter (roots h) (ends t u ∪ arcs h p)
    rw [card_roots hh] at ht
    have := card_le_card (inter_subset_right (s₁ := roots h) (s₂ := ends t u ∪ arcs h p))
    unfold E
    omega
  obtain ⟨Y,hy,hcy,hs⟩ := pick he' hE
  have hr := retained_cut a hh he ht hu hn ht' hu' hx hz hy hs (k := k) (by omega)
  rw [hc,hcy,hcz] at hr
  exact ⟨_,hr⟩

end Trim

end Directions
