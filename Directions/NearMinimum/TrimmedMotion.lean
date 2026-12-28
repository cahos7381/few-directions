module

public import Directions.NearMinimum.ProtectedArcs

/-!
# Interior counts persist after deleting vertices away from contacts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trim

open Chord Moving Filter Topology Cardinal

variable {A : Finset ℂ} {p q x : ℂ} {h k l b : ℕ}

namespace Retained

theorem unit (a : Retained h p A k) (hh : 0 < h) : Phase.UnitSet A :=
  fun _ hx => roots_unit hh (a.sub hx)

theorem focus (a : Retained h p A k) (hh : 0 < h) (ha : 3 ≤ A.card) (hp : 1 < ‖p‖) :
    Focus A p (cap A p).card ∧ Focus A (-p) (cap A (-p)).card := by
  obtain ⟨t,ht,u,hu,hn,ht',hu',htn,hun⟩ := a.endpoints
  exact ⟨⟨a.unit hh,ha,hp,⟨t,ht,u,hu,hn,ht',hu'⟩,rfl⟩,
    ⟨a.unit hh,ha,by rwa [norm_neg],⟨-t,htn,-u,hun,neg_injective.ne hn,ht'.neg,hu'.neg⟩,rfl⟩⟩

theorem stays (a : Retained h p A k) (hh : 0 < h) (ha : 3 ≤ A.card) (hp : 1 < ‖p‖) :
    ∀ᶠ q in 𝓝 p, Stable A p q ∧ Stable A (-p) (-q) := by
  obtain ⟨h₁,h₂⟩ := a.focus hh ha hp
  exact h₁.eventually.and ((continuous_neg.continuousAt (x := p)).eventually h₂.eventually)

theorem inner (a : Retained h p A k) (hh : 0 < h) (he : Even h)
    (hs : Stable A p q) (ht : Stable A (-p) (-q))
    (hc : Clear (roots h) p q) (hg : General (figure A q)) :
    (innerPoints (figure A q)).card = k := by
  have ho := hs.1
  have hsub (u) (hu : u ∈ figure A q) : innerPoints (insert u A) ⊆ innerPoints (figure A q) := by
    have hu' := insert_subset hu (Trim.sub A q)
    intro y hy
    obtain ⟨hy,hi⟩ := mem_inner.mp hy
    exact mem_inner.mpr ⟨hu' hy,interior_mono (convexHull_mono (coe_subset.mpr hu')) hi⟩
  have hm : innerPoints (figure A q) = A ∩ arcs h p := by
    rw [arcs_eq hh he]
    apply Subset.antisymm
    · intro x hx
      have hw := Hidden.inner_sub (show Solo.External h q from ⟨hh,ho⟩) hg (parent q a.sub) hx
      have hv : x ∈ cap (roots h) p ∪ cap (roots h) (-p) := by
        rcases mem_union.mp hw with h|h
        · exact mem_union_left _ (by
            by_contra hn
            exact (mem_cap.mp h).2.not_ge (hc _ (mem_sdiff.mpr ⟨(mem_cap.mp h).1,hn⟩)))
        apply mem_union_right
        by_contra hn
        exact (mem_cap.mp h).2.not_ge
          (clear_neg hh he hc _ (mem_sdiff.mpr ⟨(mem_cap.mp h).1,hn⟩))
      have hu : ‖x‖ = 1 := roots_unit hh
        ((mem_union.mp hv).elim (fun h => (mem_cap.mp h).1) (fun h => (mem_cap.mp h).1))
      refine mem_inter.mpr ⟨?_,hv⟩
      rcases mem.mp (mem_inner.mp hx).1 with rfl|rfl|ha
      · rw [norm_neg] at hu;exact (ho.ne' hu).elim
      · exact (ho.ne' hu).elim
      exact ha
    intro x hx
    obtain ⟨hx,hh⟩ := mem_inter.mp hx
    rcases mem_union.mp hh with hm|hm
    · exact hsub _ (plus _ _) (hs.2 (mem_cap.mpr ⟨hx,(mem_cap.mp hm).2⟩))
    exact hsub _ (minus _ _) (ht.2 (mem_cap.mpr ⟨hx,(mem_cap.mp hm).2⟩))
  exact (congrArg _ hm).trans a.count

end Retained


theorem Retained.determine (a : Retained h p A k) (hh : 0 < h) (he : Even h)
    (ha : 3 ≤ A.card) (hp : 1 < ‖p‖) (hg : General (figure A p)) :
    (innerPoints (figure A p)).card = k := by
  obtain ⟨h₁,h₂⟩ := a.focus hh ha hp
  exact a.inner hh he ⟨hp,fun _ hx => h₁.hidden hx⟩ ⟨h₂.outside,fun _ hx => h₂.hidden hx⟩
    (fun _ hx => le_of_not_gt (fun h =>
      (mem_sdiff.mp hx).2 (mem_cap.mpr ⟨(mem_sdiff.mp hx).1,h⟩))) hg

theorem Retained.valid (a : Retained h p A k) (hh : 4 ≤ h) (ha : OneLayer A h)
    (he : Twin.Valid h p) (hb : (roots h \ both A).card = 0) :
    Attains (A.card+2) k (2*h-2) := by
  have hg := he.general.mono (parent p a.sub)
  have hsize : 3 ≤ A.card := by have := ha.dense;omega
  have hdir := lost hh he.even ha he.nz he.off he.general
    (by rw [card_eq_zero.mp hb];simp)
  have hc := he.direction_count
  rw [he.card] at hc
  exact ⟨figure A p,size (a.unit he.pos) he.nz he.off,hg,
    a.determine he.pos he.even hsize he.outside hg,by omega⟩

theorem Retained.tangent (a : Retained h p A k) (hh : 4 ≤ h) (he : Even h)
    (ha : OneLayer A h) (hp : Focus (roots h) p l) (hb : (roots h \ both A).card = 2*b) :
    Cardinal.mk (multiClasses (A.card+2) k (2*h-2*b)) = 𝔠 := by
  have h0 : 0 < h := by omega
  have hsize : 3 ≤ A.card := by have := ha.dense;omega
  have hu := a.unit h0
  obtain ⟨t,ht,_,_,_,ht',_⟩ := a.endpoints
  obtain ⟨S,hS,hi,hf⟩ := hp.motion (a.sub ht) ht' (a.stays h0 hsize hp.outside)
  refine many_marked (span_plane hu.general hsize) hS _
    (fun i => figure A (closer p t i)) hi (fun _ _ => Trim.sub ..) (fun _ _ => plus ..) ?_
  intro i hs
  obtain ⟨w,h₁,h₂⟩ := hf i hs
  obtain ⟨hg,_,hd⟩ := twin_count hh he (a.sub ht) w
  have hq := norm_pos_iff.mp (zero_lt_one.trans h₁.1)
  have hg' := hg.mono (parent _ a.sub)
  have hl := lost hh he ha hq h₁.1.ne' hg (fun _ hx => w.other _ (mem_sdiff.mp hx).1
    (fun e => (mem_sdiff.mp hx).2 (mem_both.mpr (Or.inl (e.symm ▸ ht)))))
  exact ⟨_,hg',size hu hq h₁.1.ne',a.inner h0 he h₁ h₂ w.clear hg',by omega,rfl⟩

theorem Retained.free (a : Retained h p A k) (hh : 4 ≤ h) (he : Even h)
    (ha : OneLayer A h) (hp : Focus (roots h) p l) (hb : (roots h \ both A).card = 2*b) :
    Cardinal.mk (multiClasses (A.card+2) k (2*h+1-2*b)) = 𝔠 := by
  have h0 : 0 < h := by omega
  have hsize : 3 ≤ A.card := by have := ha.dense;omega
  have hu := a.unit h0
  obtain ⟨S,hS,f,hi,hf⟩ := hp.move (insert 0 (roots h)) (a.stays h0 hsize hp.outside)
  refine many_marked (span_plane hu.general hsize) hS f
    (fun i => figure A (f i)) hi (fun _ _ => Trim.sub ..) (fun _ _ => plus ..) ?_
  intro i hs
  obtain ⟨_,hc,⟨h₁,h₂⟩,hfr⟩ := hf i hs
  obtain ⟨hg,_,hd⟩ := free_count hh he h₁.1.ne' hfr
  have hq := norm_pos_iff.mp (zero_lt_one.trans h₁.1)
  have hg' := hg.mono (parent _ a.sub)
  have hl := lost hh he ha hq h₁.1.ne' hg (fun _ hx hd =>
    hfr.2 _ (mem_insert_of_mem (mem_sdiff.mp hx).1) (codes_mono (subset_insert ..) hd))
  exact ⟨_,hg',size hu hq h₁.1.ne',a.inner h0 he h₁ h₂ hc hg',by omega,rfl⟩

end Trim

end Directions
