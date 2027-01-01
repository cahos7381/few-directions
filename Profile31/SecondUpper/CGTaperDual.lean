/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Exact finite duality between the combined exterior and the
escape count for a common multiplier with two translations. -/

open Tail

variable {q : ℂ} {k e : ℕ} {A B U : Finset ℂ}

def missed (B : Finset ℂ) (q : ℂ) := B.filter (fun x => q*x∉B ∨ q*x+1∉B)

def good (B : Finset ℂ) (q : ℂ) := B.filter (fun x => q*x∈B ∧ q*x+1∈B)

theorem good_total (B : Finset ℂ) (q : ℂ) :
    (good B q).card+(missed B q).card=B.card := by
  have h : missed B q=B.filter (fun x => ¬(q*x∈B ∧ q*x+1∈B)) := by
    ext x
    simp only [missed,mem_filter,not_and_or]
  rw [h]
  exact card_filter_add_card_filter_not ..

def hull (A : Finset ℂ) (q : ℂ) := A ∪ joint A q

theorem hull_card (A : Finset ℂ) (q : ℂ) :
    (hull A q).card=A.card+(joint A q).card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun _ hx hy => ?_
  rcases mem_union.mp hy with hy|hy <;> exact (mem_sdiff.mp hy).2 hx

theorem hull_sub : hull A q ⊆ B ↔ ∀ x∈A, x∈B ∧ x+1∈B ∧ q*x∈B := by
  constructor
  · intro h x hx
    refine ⟨h (mem_union_left _ hx),h ?_,h ?_⟩
    · by_cases hm : x+1∈A
      · exact mem_union_left _ hm
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hm⟩))
    by_cases hm : q*x∈A
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hm⟩))
  intro h z hz
  rcases mem_union.mp hz with h'|h'
  · exact (h z h').1
  rcases mem_union.mp h' with h'|h'
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp h').1
    exact (h x hx).2.1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp h').1
  exact (h x hx).2.2

theorem good_hull (hq : q≠0) (h : hull A q⁻¹ ⊆ B) :
    A.card ≤ (good B q).card := by
  apply card_le_card_of_injOn (q⁻¹*·) _ (mul_right_injective₀ (inv_ne_zero hq)).injOn
  intro x hx
  obtain ⟨h₀,h₁,h₂⟩ := hull_sub.mp h x hx
  exact mem_filter.mpr ⟨h₂,by simpa [mul_inv_cancel_left₀ hq] using And.intro h₀ h₁⟩

theorem enlarge (hq : q≠0) (h : A.card+(joint A q⁻¹).card ≤ k) :
    ∃ B : Finset ℂ, A ⊆ B ∧ B.card=k ∧ A.card+(missed B q).card ≤ k := by
  rw [←hull_card] at h
  obtain ⟨B,hB,hc⟩ := Infinite.exists_superset_card_eq _ k h
  refine ⟨B,subset_union_left.trans hB,hc,?_⟩
  have he := good_hull hq hB
  have ht := good_total B q
  omega

theorem shrink (hq : q≠0) (h : k+(missed B q).card ≤ B.card) :
    ∃ A : Finset ℂ, A.card=k ∧ k+(joint A q⁻¹).card ≤ B.card := by
  have ht := good_total B q
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (by omega : k≤(good B q).card)
  let A := U.image (q*·)
  have ha : A.card=k := (card_image_of_injective _ (mul_right_injective₀ hq)).trans hc
  have he : hull A q⁻¹ ⊆ B := by
    refine hull_sub.mpr fun z hz => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp (hU hx)
    exact ⟨h₁,h₂,by simpa [inv_mul_cancel_left₀ hq] using h₀⟩
  refine ⟨A,ha,?_⟩
  have hh := card_le_card he
  rwa [hull_card,ha] at hh

theorem duality (hq : q≠0) (k e : ℕ) :
    (∃ A : Finset ℂ, A.card=k ∧ (joint A q⁻¹).card ≤ e) ↔
      ∃ B : Finset ℂ, B.card=k+e ∧ (missed B q).card ≤ e := by
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨B,_,hb,h⟩ := enlarge (k:=k+e) hq (by rw [ha];exact Nat.add_le_add_left he _)
    exact ⟨B,hb,by omega⟩
  rintro ⟨B,hb,he⟩
  obtain ⟨A,ha,h⟩ := shrink (k:=k) hq (by rw [hb];exact Nat.add_le_add_left he _)
  exact ⟨A,ha,by omega⟩

open Real

theorem half_logs {N K : ℝ} (hn : 2≤N) (hk : N≤K) (hh : K≤2*N) :
    log (log K)-1 ≤ log (log N) ∧ log (log N) ≤ log (log K) := by
  have hn' : 0<N := by linarith
  have hk' : 0<K := by linarith
  have hl : 0<log N := log_pos (by linarith)
  have hv : 0<log K := log_pos (by linarith)
  have hu := log_le_log hk' (by nlinarith : K≤N^2)
  rw [log_pow] at hu
  norm_num at hu
  have hh' := log_le_log hv hu
  rw [log_mul (by norm_num) hl.ne'] at hh'
  exact ⟨by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)],
    log_le_log hl (log_le_log hn' hk)⟩

theorem small_miss {K E : ℝ} (hk : 1<K)
    (hl : 501≤log (log K)) (hc : E*log K≤K*log (log K)) :
    2*E≤K ∧ E*log (log K)≤K := by
  have hp := zero_lt_one.trans hk
  have hh := log_pos hk
  have hx : 0<log (log K) := by linarith
  have hv := Tail.log_square hx hh
  constructor
  · apply le_of_mul_le_mul_right _ hh
    have ht : 2*log (log K)≤log K := by
      nlinarith [mul_le_mul_of_nonneg_left hl hx.le]
    linarith only [mul_le_mul_of_nonneg_left ht hp.le,hc]
  apply le_of_mul_le_mul_right _ hh
  linarith only [mul_le_mul_of_nonneg_left hv hp.le,mul_le_mul_of_nonneg_right hc hx.le]

theorem pull_lower (ha : 2≤B.card) (hs : Transcendental ℚ q) :
    (B.card:ℝ)*(log (log B.card)-501) ≤ ((missed B q).card:ℝ)*log B.card := by
  let e := (missed B q).card
  let k := B.card
  have hk : 1<(k:ℝ) := by exact_mod_cast (show 1<k from ha)
  have hE : 0≤(e:ℝ) := Nat.cast_nonneg _
  have hp := zero_lt_one.trans hk
  have hL := log_pos hk
  change (k:ℝ)*(log (log (k:ℝ))-501)≤(e:ℝ)*log (k:ℝ)
  by_cases hl : 501≤log (log (k:ℝ))
  · by_cases hc : (e:ℝ)*log (k:ℝ)≤(k:ℝ)*log (log (k:ℝ))
    · have hq : q≠0 := fun h => hs (h.symm ▸ isAlgebraic_zero)
      have hs' : Transcendental ℚ q⁻¹ := fun h => hs (by simpa using h.inv)
      obtain ⟨ht,he⟩ := small_miss hk hl hc
      have ht' : 2*e≤k := by exact_mod_cast ht
      obtain ⟨A,hA,hJ⟩ := shrink (k:=k-e) (B:=B) hq (by change k-e+e≤k;omega)
      have h₁ : 3≤k := by
        have h : 3≤(k:ℝ) := by
          linarith [log_le_sub_one_of_pos hL,log_le_sub_one_of_pos hp]
        exact_mod_cast h
      have h₂ : 2≤A.card := by omega
      have h₃ : (A.card:ℝ)≤(k:ℝ) := by exact_mod_cast (show A.card≤k by omega)
      have h₄ : (k:ℝ)≤2*(A.card:ℝ) := by exact_mod_cast (show k≤2*A.card by omega)
      have h₅ : (A.card:ℝ)+(e:ℝ)=(k:ℝ) := by exact_mod_cast (show A.card+e=k by omega)
      have h₆ : ((joint A q⁻¹).card:ℝ) ≤ (e:ℝ) := by
        exact_mod_cast (show (joint A q⁻¹).card≤e by change k-e+_≤k at hJ;omega)
      have hu := joint_lower_second h₂ hs'
      have hv := (half_logs (by exact_mod_cast h₂ : (2:ℝ)≤A.card) h₃ h₄).1
      have hw := log_le_log (show 0<(A.card:ℝ) by positivity) h₃
      have hy := mul_le_mul h₆ hw (log_natCast_nonneg A.card) hE
      linarith only [hu,hy,he,hE,h₅,congrArg (·*log (log (k:ℝ))) h₅,
        mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg A.card)]
    linarith
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)).trans (mul_nonneg hE hL.le)

end Directions.Critical.ComplexGap.Taper
