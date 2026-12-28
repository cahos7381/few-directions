module

public import Directions.Occupancy.GridJoin

/-!
# Splitting only those columns that contain a pole
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid

variable {α : Type*} {T : Finset α} {x y z : α → ℝ} {U V : Finset ℝ} {L K : ℕ}

def cut (U A : Finset ℝ) (L : ℕ) (t : ℝ) := bin U L t + rank A t

theorem cut_mono (U A : Finset ℝ) (L : ℕ) : Monotone (cut U A L) :=
  fun _ _ h => Nat.add_le_add (bin_mono U L h) (rank_mono A h)

theorem cut_split {A : Finset ℝ} {a b : ℝ} (h : cut U A L a = cut U A L b) :
    bin U L a = bin U L b ∧ rank A a = rank A b := by
  unfold cut at h
  rcases le_total a b with hi|hi
  · have := rank_mono A hi
    have := bin_mono U L hi
    omega
  have := rank_mono A hi
  have := bin_mono U L hi
  omega

theorem uncut {A : Finset ℝ} {a b t : ℝ} (h : cut U A L a = cut U A L b)
    (ht : t ∈ Set.uIcc a b) (ha : a ∉ A) (hb : b ∉ A) :
    t ∉ A ∧ cut U A L a = cut U A L t := by
  have e := (cut_split h).2
  rcases Set.mem_uIcc.mp ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨fun hm => ?_,le_antisymm (cut_mono U A L h₁) ((cut_mono U A L h₂).trans_eq h.symm)⟩
    have hs := rank_strict hm (lt_of_le_of_ne h₂ (fun he => hb (he ▸ hm)))
    exact hs.not_ge (e.symm.le.trans (rank_mono A h₁))
  refine ⟨fun hm => ?_,le_antisymm (h.le.trans (cut_mono U A L h₁)) (cut_mono U A L h₂)⟩
  have hs := rank_strict hm (lt_of_le_of_ne h₂ (fun he => ha (he ▸ hm)))
  exact hs.not_ge (e.le.trans (rank_mono A h₁))

theorem cut_le {A : Finset ℝ} (hx : ∀ i ∈ T, x i ∈ U) (hA : A.card ≤ 2) :
    (T.image fun i => cut U A L (x i)).card ≤ U.card/L+3 := by
  rw [←card_range (U.card/L+3)]
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hi
  have h₁ : rank A (x i) ≤ A.card := card_filter_le ..
  have h₂ := Nat.div_le_div_right (c := L) (rank_lt (hx i hi)).le
  rw [mem_range,cut,bin]
  omega

theorem Curve.refine (hr : Curve T x z) (hn : ∀ w, ∃ i ∈ T, z i ≠ w) (U : Finset ℝ)
    (L : ℕ) : ∃ A : Finset ℝ, A.card ≤ 2 ∧ Covered T (fun i => cut U A L (x i)) z 2 := by
  obtain ⟨u,v,h⟩ := hr
  obtain ⟨l,hl,_⟩ := hn 0
  obtain ⟨A,hA,hA'⟩ := zeros v (h l hl).1
  let E := A.filter fun t => v.eval t = 0
  refine ⟨E,(card_filter_le ..).trans hA,?_⟩
  intro w
  obtain ⟨k,hk,hk'⟩ := hn w
  let q : Quad ℝ := ⟨u.a-w*v.a,u.b-w*v.b,u.c-w*v.c⟩
  have he (i) (hi : i ∈ T) : q.eval (x i) = (z i-w)*v.eval (x i) := by
    have ht : z i * v.eval (x i) = u.eval (x i) := (h i hi).2
    unfold q
    simp only [Quad.eval] at ht ⊢
    linear_combination -ht
  have hv : v.eval (x k) ≠ 0 := (h k hk).1
  obtain ⟨B,hB,hB'⟩ := zeros q (by rw [he k hk];exact mul_ne_zero (sub_ne_zero.mpr hk') hv)
  refine ⟨B.image (cut U E L),card_image_le.trans hB,?_⟩
  intro i hi j hj hc ha hb
  let f (t : ℝ) := q.eval t * v.eval t
  have hf : Continuous f := by unfold f Quad.eval;fun_prop
  have hs (i) (hi : i ∈ T) : f (x i) = (z i-w)*(v.eval (x i))^2 := by
    unfold f;rw [he i hi];ring
  have hf₁ : f (x i) ≤ 0 := by
    rw [hs i hi];exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sq_nonneg _)
  have hf₂ : 0 ≤ f (x j) := by
    rw [hs j hj];exact mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)
  obtain ⟨t,ht,hz⟩ := intermediate_value_uIcc (a := x i) (b := x j) hf.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hf₁,hf₂⟩))
  obtain ⟨hn',he'⟩ := uncut hc ht (fun ht => (h _ hi).1 (mem_filter.mp ht).2)
    (fun ht => (h _ hj).1 (mem_filter.mp ht).2)
  have hnv : v.eval t ≠ 0 := fun he => hn' (mem_filter.mpr ⟨hA' _ he,he⟩)
  exact mem_image.mpr ⟨t,hB' _ ((mul_eq_zero.mp hz).resolve_right hnv),he'.symm⟩

theorem refinement {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) :
    (s.image f).card ≤ (s.image g).card := by
  have hf (a) (ha : a ∈ s.image f) := mem_image.mp ha
  choose F hF hF' using hf
  apply card_le_card_of_injective (f := fun x => ⟨g (F x x.property),
    mem_image_of_mem _ (hF x x.property)⟩)
  intro x y he
  exact Subtype.ext ((hF' _ x.property).symm.trans ((h _ (hF _ x.property)
    _ (hF _ y.property) (congrArg Subtype.val he)).trans (hF' _ y.property)))

theorem thin {S : Finset Pt} (hs : S ⊆ U ×ˢ V) (hl : 0 < L) (hk : 0 < K)
    (hc : Curve S Prod.fst Prod.snd) :
    (S.image (box U V L K)).card ≤ U.card/L+3 + (V.card/K+1)*2 := by
  have hx : ∀ i ∈ S, i.1 ∈ U := fun i hi => (mem_product.mp (hs hi)).1
  have hy : ∀ i ∈ S, i.2 ∈ V := fun i hi => (mem_product.mp (hs hi)).2
  by_cases hn : ∀ w, ∃ i ∈ S, i.2 ≠ w
  · obtain ⟨A,hA,ha⟩ := hc.refine hn U L
    let J := S.image fun i => (cut U A L i.1,bin V K i.2)
    have hj : J.card ≤ U.card/L+3 + (V.card/K+1)*2 := by
      refine (common ha (identity S Prod.snd V K)).trans (Nat.add_le_add ?_
        (Nat.mul_le_mul_right _ (bins_le hy hk)))
      rw [mul_one]
      exact cut_le hx hA
    have hle := refinement (s := S)
      (f := box U V L K) (g := fun i : Pt => (cut U A L i.1,bin V K i.2))
      (fun _ _ _ _ he => by
        simp only [box,Prod.mk.injEq] at he ⊢
        exact ⟨(cut_split he.1).1,he.2⟩)
    exact hle.trans hj
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  have hi : S.image (box U V L K) ⊆
      (S.image fun i => bin U L i.1).image (fun j => (j,bin V K w)) := by
    apply image_subset_iff.mpr
    intro i h
    refine mem_image.mpr ⟨bin U L i.1,mem_image.mpr ⟨i,h,rfl⟩,?_⟩
    exact Prod.ext rfl (congrArg (bin V K) (hw i h).symm)
  have := (card_le_card hi).trans (card_image_le.trans (bins_le hx hl))
  omega

end Strips

end Directions
