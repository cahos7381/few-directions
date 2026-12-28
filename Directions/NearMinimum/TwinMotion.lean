module

public import Directions.NearMinimum.CapTangent

/-!
# Continuous families with two opposite points

For even n and even interior count, moving the two poles away
from the double contact gives continuum many classes at 2n−4.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Cardinal Filter Topology Chord

variable {p q t x : ℂ} {h k n : ℕ}

theorem neg_root (hh : 0 < h) (he : Even h) (hx : x ∈ roots h) : -x ∈ roots h := by
  rwa [mem_roots hh,he.neg_pow,←mem_roots hh]

theorem neg_cap (hh : 0 < h) (he : Even h) (p : ℂ) :
    cap (roots h) (-p) = (cap (roots h) p).image (-·) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hh'⟩ := mem_cap.mp hx
    refine mem_image.mpr ⟨-x,mem_cap.mpr ⟨neg_root hh he hx,?_⟩,neg_neg _⟩
    rwa [map_neg,mul_neg,←neg_mul] at hh'
  intro hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hy,hh'⟩ := mem_cap.mp hy
  exact mem_cap.mpr ⟨neg_root hh he hy,by rwa [map_neg,neg_mul_neg]⟩

theorem Focus.opposite (a : Focus (roots h) p k) (hh : 0 < h) (he : Even h) :
    Focus (roots h) (-p) k := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  exact ⟨a.unit,a.size,by rw [norm_neg];exact a.outside,
    ⟨-t,neg_root hh he ht,-u,neg_root hh he hu,neg_inj.not.mpr hn,ht'.neg,hu'.neg⟩,
    by rw [neg_cap hh he,card_image_of_injective _ neg_injective,a.count]⟩

theorem clear_neg (hh : 0 < h) (he : Even h) (hc : Clear (roots h) p q) :
    Clear (roots h) (-p) (-q) := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hn' : -x ∉ cap (roots h) p := by
    intro hm
    exact hn (mem_cap.mpr ⟨hx,by rw [map_neg,mul_neg,← neg_mul];exact (mem_cap.mp hm).2⟩)
  rw [map_neg,mul_neg,←neg_mul]
  exact hc _ (mem_sdiff.mpr ⟨neg_root hh he hx,hn'⟩)

theorem twin_inner (a : Focus (roots h) p k) (hh : 0 < h) (he : Even h)
    (hs : Stable (roots h) p q) (ht : Stable (roots h) (-p) (-q))
    (hc : Clear (roots h) p q) (hg : General (Twin.config h q)) :
    (innerPoints (Twin.config h q)).card = 2*k := by
  have hq := hs.1
  have hbound (x) (hx : x ∈ Twin.config h q) : ‖x‖ ≤ ‖q‖ := by
    rcases Twin.mem.mp hx with rfl|rfl|hx
    · exact (norm_neg _).le
    · exact le_rfl
    rw [a.unit _ hx]
    exact hq.le
  have hl {x : ℂ} (hx : x ∈ innerPoints (Twin.config h q)) (heq : ‖x‖ = ‖q‖) : False := by
    have hx0 := norm_pos_iff.mp (zero_lt_one.trans (hq.trans_eq heq.symm))
    exact inner_not_vertex hx (furthest hg (mem_inner.mp hx).1 hx0 (fun y hy => (hbound _ hy).trans_eq heq.symm))
  have hsub (u : ℂ) (hu : u ∈ Twin.config h q) :
      innerPoints (insert u (roots h)) ⊆ innerPoints (Twin.config h q) := by
    intro y hy
    have hs' := insert_subset hu (Twin.sub (h := h) (p := q))
    obtain ⟨hy,hi⟩ := mem_inner.mp hy
    exact mem_inner.mpr ⟨hs' hy,interior_mono (convexHull_mono (coe_subset.mpr hs')) hi⟩
  have hcap : innerPoints (Twin.config h q) = cap (roots h) p ∪ cap (roots h) (-p) := by
    refine Subset.antisymm ?_ (union_subset (hs.2.trans (hsub _ Twin.pos_mem))
      (ht.2.trans (hsub _ Twin.neg_mem)))
    intro x hx
    have hnx := inner_not_vertex hx
    rcases Twin.mem.mp (mem_inner.mp hx).1 with rfl|rfl|hr
    · exact (hl hx (norm_neg _)).elim
    · exact (hl hx rfl).elim
    by_contra h
    have h₁ := hc x (mem_sdiff.mpr ⟨hr,fun h' => h (mem_union_left _ h')⟩)
    have h₂ := clear_neg hh he hc x (mem_sdiff.mpr ⟨hr,fun h' => h (mem_union_right _ h')⟩)
    apply hnx (unit_visible hg (Twin.sub hr) (a.unit _ hr) ?_)
    intro y hy
    rcases Twin.mem.mp hy with rfl|rfl|hy
    · exact Or.inr h₂
    · exact Or.inr h₁
    exact Or.inl (a.unit _ hy)
  rw [hcap,card_union_of_disjoint (show Disjoint (cap (roots h) p) (cap (roots h) (-p)) from
    Twin.arcs_disjoint h p),a.count,(a.opposite hh he).count,two_mul]

theorem twin_count (hh : 4 ≤ h) (he : Even h) (ht : t ∈ roots h)
    (b : TangentMotion (roots h) p t q) :
    General (Twin.config h q) ∧ (Twin.config h q).card = h+2 ∧
    (lines (Twin.config h q)).card = 2*h := by
  have h0 : 0 < h := by omega
  have ho := b.stays.1.ne'
  have hq := norm_pos_iff.mp (zero_lt_one.trans b.stays.1)
  have hnot : q ∉ roots h := fun h => ho (roots_unit h0 h)
  have hnot' : -q ∉ insert q (roots h) := by
    intro e
    rcases mem_insert.mp e with h|h
    · exact hq (neg_eq_self.mp h)
    exact ho (by rw [←norm_neg,roots_unit h0 h])
  obtain ⟨hG,hc⟩ := tangent_count hh ht ho (b.touch.fan_eq (roots_unit h0 ht) ho) b.other
  have hi := hG.fan_injective (mem_insert_self ..) (subset_insert ..) hnot
  have hg := Twin.general_opposite h0 he hq ho hi
  refine ⟨hg,by rw [Twin.config,card_insert_of_notMem hnot',card_insert_of_notMem hnot,
    card_roots h0],?_⟩
  have hax : code q ∉ codes (insert q (roots h)) := by
    rw [codes_insert hnot]
    intro hx
    obtain ⟨x,hx,he'⟩ := mem_image.mp ((mem_union.mp hx).resolve_left b.axis)
    exact axis_distinct hg Twin.pos_mem Twin.neg_mem hq (Twin.sub hx) (roots_unit h0 hx) ho he'
  have heq : codes (Twin.config h q) = insert (code q) (codes (insert q (roots h))) := by
    apply Subset.antisymm
    · rw [Twin.config,codes_insert hnot']
      apply union_subset (subset_insert ..)
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rcases mem_insert.mp hy with rfl|hy
      · rw [fan,code_sub_swap,pole_code hq]
        exact mem_insert_self ..
      rw [←Filling.neg_fan,codes_insert hnot]
      exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (neg_root h0 he hy)))
    apply insert_subset _ (codes_mono (subset_insert ..))
    rw [←pole_code hq]
    exact code_sub_mem Twin.neg_mem Twin.pos_mem (fun e => hq (neg_eq_self.mp e))
  rw [card_lines,heq,card_insert_of_notMem hax,←card_lines,hc]
  omega


theorem twin_many (hh : 4 ≤ h) (he : Even h) (hk : 2*k+3 ≤ h) :
    Cardinal.mk (multiClasses (h+2) (2*k) (2*h)) = 𝔠 := by
  let p := Twin.pole h (k+1)
  have a : Focus (roots h) p k := regular_focus hk
  have h0 : 0 < h := by omega
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  have hr : ∀ᶠ q in 𝓝 p, Stable (roots h) (-p) (-q) :=
    (continuous_neg.continuousAt (x := p)).eventually (a.opposite h0 he).eventually
  obtain ⟨S,hS,hi,hf⟩ := a.motion ht ht' hr
  refine many_marked (span_plane a.unit.general a.size) hS _
    (fun r => Twin.config h (closer p t r)) hi (fun _ _ => Twin.sub) (fun _ _ => Twin.pos_mem) ?_
  intro r hr'
  obtain ⟨b,hb⟩ := hf r hr'
  obtain ⟨hg,hc,hd⟩ := twin_count hh he ht b
  exact ⟨_,hg,hc,twin_inner a h0 he b.stays hb b.clear hg,hd,rfl⟩

theorem even_four_many (hn : 6 ≤ n) (he : Even n) (hk : k+5 ≤ n) (ho : Even k) :
    Cardinal.mk (multiClasses n k (2*n-4)) = 𝔠 := by
  obtain ⟨j,hj⟩ := ho
  rw [Nat.even_iff] at he
  have ht := twin_many (h := n-2) (k := j) (by omega) (Nat.even_iff.mpr (by omega)) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n),show 2*j = k by omega,show 2*(n-2) = 2*n-4 by omega] at ht

end Moving

end Directions
