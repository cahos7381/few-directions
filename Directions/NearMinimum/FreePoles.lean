module

public import Directions.NearMinimum.PolarReduction

/-!
# Freely moving opposite poles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Cardinal Chord Filter Topology

variable {A B : Finset ℂ} {p q : ℂ} {h n k : ℕ}

theorem fresh_family (B : Finset ℂ) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ S : Set ℝ, Cardinal.mk S = 𝔠 ∧ ∃ f : ℝ → ℂ, Set.InjOn f S ∧
      ∀ t ∈ S, f t ∈ U ∧ Fresh B (f t) := by
  obtain ⟨b,hb,hf⟩ := fresh_open B ho hu
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ho.inter (open_fresh B)) b (Set.mem_inter hb hf)
  refine ⟨_,mk_Ioo_real hr,fun t => b+t,
    (fun _ _ _ _ e => ofReal_injective (add_left_cancel e)),?_⟩
  intro t ht
  apply hs
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_of_nonneg ht.1.le]
  exact ht.2

theorem Focus.move (a : Focus A p k) (B : Finset ℂ)
    {R : ℂ → Prop} (hR : ∀ᶠ q in 𝓝 p, R q) :
    ∃ S : Set ℝ, Cardinal.mk S = 𝔠 ∧ ∃ f : ℝ → ℂ, Set.InjOn f S ∧
      ∀ t ∈ S, Stable A p (f t) ∧ Clear A p (f t) ∧ R (f t) ∧ Fresh B (f t) := by
  let U := {q | Stable A p q ∧ R q}
  let T := {q : ℂ | ∀ x ∈ A \ cap A p, (x*conj q).re < 1}
  have hp : p ∈ interior U := mem_interior_iff_mem_nhds.mpr (a.eventually.and hR)
  have hne : (interior U ∩ T).Nonempty := by
    have hc : Continuous (fun r : ℝ => r • p) := by fun_prop
    have hs : ∀ᶠ r : ℝ in 𝓝[<] 1, r • p ∈ interior U :=
      (hc.continuousWithinAt (x := 1) (s := Set.Iio 1))
        (isOpen_interior.mem_nhds (by simpa using hp))
    obtain ⟨r,hr,hr'⟩ := (hs.and (show ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0:ℝ) 1 from
      Ioo_mem_nhdsLT zero_lt_one)).exists
    refine ⟨_,hr,?_⟩
    intro x hx
    have hle : (x*conj p).re ≤ 1 :=
      le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_cap.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
    rw [real_smul,map_mul,conj_ofReal,mul_left_comm x (r : ℂ),re_ofReal_mul]
    exact (mul_le_of_le_one_right hr'.1.le hle).trans_lt hr'.2
  obtain ⟨S,hs,f,hi,hf⟩ := fresh_family B (isOpen_interior.inter (clear_open A p)) hne
  refine ⟨S,hs,f,hi,?_⟩
  intro t ht
  obtain ⟨⟨hu,hc⟩,hfr⟩ := hf _ ht
  exact ⟨(interior_subset hu).1,(fun x hx => (hc x hx).le),(interior_subset hu).2,hfr⟩

theorem pair_codes (hh : 0 < h) (he : Even h) (hq : q ≠ 0) (ho : ‖q‖ ≠ 1) :
    codes (Twin.config h q) = insert (code q) (codes (insert q (roots h))) := by
  have hnot : q ∉ roots h := fun h => ho (roots_unit hh h)
  have hnot' : -q ∉ insert q (roots h) := by
    intro e
    rcases mem_insert.mp e with h|h
    · exact hq (neg_eq_self.mp h)
    exact ho (by rw [←norm_neg,roots_unit hh h])
  apply Subset.antisymm
  · rw [Twin.config,codes_insert hnot']
    apply union_subset (subset_insert ..)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hy with rfl|hy
    · rw [fan,code_sub_swap,pole_code hq]
      exact mem_insert_self ..
    rw [←Filling.neg_fan,codes_insert hnot]
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (neg_root hh he hy)))
  apply insert_subset _ (codes_mono (subset_insert ..))
  rw [←pole_code hq]
  exact code_sub_mem Twin.neg_mem Twin.pos_mem (fun e => hq (neg_eq_self.mp e))


theorem free_count (hh : 4 ≤ h) (he : Even h) (ho : ‖q‖ ≠ 1)
    (hf : Fresh (insert 0 (roots h)) q) :
    General (Twin.config h q) ∧ (Twin.config h q).card = h+2 ∧
    (lines (Twin.config h q)).card = 2*h+1 := by
  have h0 : 0 < h := by omega
  have hq : q ≠ 0 := fun e => hf.1 (mem_insert.mpr (Or.inl e))
  have hfr : Fresh (roots h) q := ⟨fun h => hf.1 (mem_insert_of_mem h),
    fun _ hx hd => hf.2 _ (mem_insert_of_mem hx) (codes_mono (subset_insert ..) hd)⟩
  have hnot' : -q ∉ insert q (roots h) := by
    intro e
    rcases mem_insert.mp e with h|h
    · exact hq (neg_eq_self.mp h)
    exact ho (by rw [←norm_neg,roots_unit h0 h])
  have hg := Twin.general_opposite h0 he hq ho hfr.inj
  refine ⟨hg,by rw [Twin.config,card_insert_of_notMem hnot',card_insert_of_notMem hfr.1,
    card_roots h0],?_⟩
  have hax : code q ∉ codes (insert q (roots h)) := by
    rw [codes_insert hfr.1]
    intro hx
    rcases mem_union.mp hx with hx|hx
    · have := hf.2 0 (mem_insert_self ..)
      rw [fan,zero_sub,code_neg] at this
      exact this (codes_mono (subset_insert ..) hx)
    obtain ⟨x,hx,he'⟩ := mem_image.mp hx
    exact axis_distinct hg Twin.pos_mem Twin.neg_mem hq (Twin.sub hx) (roots_unit h0 hx) ho he'
  have hreg := OneLayer.of_dense h0 (Subset.refl (roots h)) (by rw [card_roots h0];omega)
  rw [card_lines,pair_codes h0 he hq ho,card_insert_of_notMem hax,←card_lines,
    hfr.count,card_roots h0,card_lines,hreg.card h0,two_mul]

theorem pair_free_many (hh : 4 ≤ h) (he : Even h) (hk : 2*k+3 ≤ h) :
    Cardinal.mk (multiClasses (h+2) (2*k) (2*h+1)) = 𝔠 := by
  let p := Twin.pole h (k+1)
  have a : Focus (roots h) p k := regular_focus hk
  have h0 : 0 < h := by omega
  have hr : ∀ᶠ q in 𝓝 p, Stable (roots h) (-p) (-q) :=
    (continuous_neg.continuousAt (x := p)).eventually (a.opposite h0 he).eventually
  obtain ⟨S,hS,f,hi,hf⟩ := a.move (insert 0 (roots h)) hr
  refine many_marked (span_plane a.unit.general a.size) hS f
    (fun t => Twin.config h (f t)) hi (fun _ _ => Twin.sub) (fun _ _ => Twin.pos_mem) ?_
  intro r hr'
  obtain ⟨hs,hc,ht,hfr⟩ := hf r hr'
  obtain ⟨hg,hn,hd⟩ := free_count hh he hs.1.ne' hfr
  exact ⟨_,hg,hn,twin_inner a h0 he hs ht hc hg,hd,rfl⟩

theorem even_three_many (hn : 6 ≤ n) (he : Even n) (hk : k+5 ≤ n) (ho : Even k) :
    Cardinal.mk (multiClasses n k (2*n-3)) = 𝔠 := by
  obtain ⟨j,hj⟩ := ho
  rw [Nat.even_iff] at he
  have ht := pair_free_many (h := n-2) (k := j) (by omega) (Nat.even_iff.mpr (by omega)) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n),show 2*j = k by omega,
    show 2*(n-2)+1 = 2*n-3 by omega] at ht

end Moving

end Directions
