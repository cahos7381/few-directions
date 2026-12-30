/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.MarkedSlope
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Interpolation through uncovered crossings

A nonzero polynomial in two variables can be made to vanish on an arbitrary
finite set of dual intersection points. Its highest nonzero homogeneous
part survives restriction to the dual lines as a polynomial in their slopes.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope

variable {F ι : Type*} [Field F] {t : ℕ} {S : Finset ι} {x y z : ι → F}
  {E : Finset F} {R : Finset (F × F)}

namespace Mask

/-- The first index is the total degree, the second is the exponent of Z. -/
def shape (t : ℕ) : Finset (ℕ × ℕ) :=
  (range (t+1)).biUnion fun a => (range (a+1)).image (Prod.mk a)

theorem indices {a : ℕ × ℕ} (ha : a ∈ shape t) : a.2 ≤ a.1 ∧ a.1 ≤ t := by
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hv),Nat.le_of_lt_succ (mem_range.mp hu)⟩

theorem size (t : ℕ) : (shape t).card * 2 = (t+1)*(t+2) := by
  have hp : (↑(range (t+1)) : Set ℕ).PairwiseDisjoint
      (fun a => (range (a+1)).image (Prod.mk a)) := by
    intro i _ j _ he
    apply disjoint_left.mpr
    intro p hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,hv⟩ := mem_image.mp hj
    exact he (congrArg Prod.fst hv.symm)
  unfold shape
  rw [card_biUnion hp]
  have hh (a : ℕ) : ((range (a+1)).image (Prod.mk a)).card = a+1 := by
    rw [card_image_of_injective _ (by intro b c he; exact congrArg Prod.snd he),card_range]
  simp only [hh,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one,add_mul,
    sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

def degree {t : ℕ} (a : ↥(shape t)) : ℕ := a.val.1
def power {t : ℕ} (a : ↥(shape t)) : ℕ := a.val.2

theorem power_le (a : ↥(shape t)) : power a ≤ degree a := (indices a.property).1
theorem degree_le (a : ↥(shape t)) : degree a ≤ t := (indices a.property).2

def mon (a : ↥(shape t)) (p : F × F) : F :=
  p.1 ^ (degree a - power a) * p.2 ^ power a

def conditions (t : ℕ) (R : Finset (F × F)) : (↥(shape t) → F) →ₗ[F] (↥R → F) where
  toFun c p := ∑ a, c a * mon a p.val
  map_add' c d := by ext p; simp [add_mul,sum_add_distrib]
  map_smul' u c := by ext p; simp [mul_sum,mul_assoc]

theorem vanish (ht : 2 * R.card < (t+1)*(t+2)) :
    ∃ (c : ↥(shape t) → F) (U : Finset ↥(shape t)), U.Nonempty ∧
      (∀ a ∈ U, c a ≠ 0) ∧ ∀ p ∈ R, (∑ a ∈ U, c a * mon a p) = 0 := by
  have hk : ¬(∀ c, conditions t R c = 0 → c = 0) := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
    simp only [Module.finrank_pi,Fintype.card_coe] at hh
    have hs := size t
    omega
  push Not at hk
  obtain ⟨c,hc,hc'⟩ := hk
  let U := univ.filter fun a => c a ≠ 0
  refine ⟨c,U,?_,fun a ha => (mem_filter.mp ha).2,?_⟩
  · by_contra h
    apply hc'
    funext a
    by_contra ha
    exact h ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  intro p hp
  have hq : (∑ a, c a * mon a p) = 0 := congrFun hc ⟨p,hp⟩
  rw [← hq]
  apply sum_subset (filter_subset ..)
  intro a ha hna
  have he : c a = 0 := by_contra fun hh => hna (mem_filter.mpr ⟨ha,hh⟩)
  rw [he,zero_mul]

def term (a : ↥(shape t)) (i : ι) (x y : ι → F) : F[X] :=
  X ^ (degree a - power a) * ray x y i ^ power a

theorem ray_le (x y : ι → F) (i : ι) : (ray x y i).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp))

theorem term_le (a : ↥(shape t)) (i : ι) (x y : ι → F) :
    (term a i x y).natDegree ≤ degree a := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  have hp : (ray x y i ^ power a).natDegree ≤ power a :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (power a) (ray_le x y i))
  have hv := power_le a
  omega

theorem term_top (a : ↥(shape t)) (i : ι) (x y : ι → F) :
    (term a i x y).coeff (degree a) = x i ^ power a := by
  have hq : (ray x y i ^ power a).natDegree ≤ power a :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (power a) (ray_le x y i))
  have he := coeff_mul_add_eq_of_natDegree_le
    (natDegree_X_pow (R:=F) (degree a - power a)).le hq
  rw [Nat.sub_add_cancel (power_le a),coeff_X_pow_self,one_mul] at he
  have hp := coeff_pow_of_natDegree_le (m:=power a) (ray_le x y i)
  rw [mul_one] at hp
  rw [hp] at he
  simpa [term,ray,coeff_sub,coeff_C_mul,coeff_C] using he

theorem term_eval (a : ↥(shape t)) (i : ι) (x y : ι → F) (v : F) :
    (term a i x y).eval v = mon a (v,(ray x y i).eval v) := by
  simp [term,mon]

/-- Restrict an auxiliary polynomial to every line, retaining the true
highest homogeneous part even when the degree bound is not attained. -/
theorem build (ht : 2 * R.card < (t+1)*(t+2)) (x y : ι → F) :
    ∃ (k : ℕ) (J : F[X]) (W : ι → F[X]), k ≤ t ∧ J ≠ 0 ∧ J.natDegree ≤ k ∧
      (∀ i, (W i).natDegree ≤ k) ∧ (∀ i, (W i).coeff k = J.eval (x i)) ∧
      (∀ i j v, (ray x y i).eval v = (ray x y j).eval v →
        (W i).eval v = (W j).eval v) ∧
      ∀ i v, (v,(ray x y i).eval v) ∈ R → (W i).eval v = 0 := by
  obtain ⟨c,U,hu,hc,hv⟩ := vanish ht
  obtain ⟨b,hb,hb'⟩ := exists_max_image U degree hu
  let K := U.filter fun a => degree a = degree b
  let J : F[X] := ∑ a ∈ K, C (c a) * X^power a
  let W (i : ι) : F[X] := ∑ a ∈ U, C (c a) * term a i x y
  refine ⟨degree b,J,W,degree_le b,?_,?_,?_,?_,?_,?_⟩
  · have he : J.coeff (power b) = c b := by
      unfold J
      rw [finsetSum_coeff,sum_eq_single_of_mem b (show b ∈ K from mem_filter.mpr ⟨hb,rfl⟩)]
      · simp
      intro a ha hn
      have hd := (mem_filter.mp ha).2
      have hne : power b ≠ power a := fun h =>
        hn (Subtype.ext (Prod.ext hd h.symm))
      rw [coeff_C_mul_X_pow,ite_eq_right hne]
    intro hz
    rw [hz,coeff_zero] at he
    exact hc _ hb he.symm
  · apply natDegree_sum_le_of_forall_le
    intro a ha
    exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow ..).le.trans
      ((power_le a).trans (hb' a (mem_filter.mp ha).1)))
  · intro i
    apply natDegree_sum_le_of_forall_le
    intro a ha
    exact (natDegree_C_mul_le ..).trans ((term_le ..).trans (hb' a ha))
  · intro i
    unfold W J K
    rw [finsetSum_coeff,eval_finsetSum,sum_filter]
    refine sum_congr rfl ?_
    intro a ha
    by_cases he : degree a = degree b
    · rw [ite_eq_left he,coeff_C_mul,← he,term_top,eval_mul,eval_C,eval_pow,eval_X]
    rw [ite_eq_right he,coeff_eq_zero_of_natDegree_lt]
    exact ((natDegree_C_mul_le ..).trans (term_le ..)).trans_lt (lt_of_le_of_ne (hb' a ha) he)
  · intro i j v he
    simp only [W,eval_finsetSum,eval_mul,eval_C,term_eval,he]
  · intro i v hi
    simpa only [W,eval_finsetSum,eval_mul,eval_C,term_eval] using (hv _ hi)

end Mask

def AlmostCovers (S : Finset ι) (x y z : ι → F) (E : Finset F) (R : Finset (F × F)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, z i ≠ z j → slope x y i j ∈ E ∨
    (slope x y i j,(ray x y i).eval (slope x y i j)) ∈ R

/-- Missing dual crossings cost at most t additional degrees and a common
nonzero denominator of degree at most t. -/
theorem common_mask (h : Regular S x y) (ht : 2 * R.card < (t+1)*(t+2)) :
    ∃ J : F[X], J.natDegree ≤ t ∧ J ≠ 0 ∧
      ∀ z : ι → F, AlmostCovers S x y z E R → ∃ H : F[X], H.natDegree ≤ E.card+t ∧
        ∀ i ∈ S, H.eval (x i) = z i * J.eval (x i) := by
  obtain ⟨k,J,W,hk,hj,hj',hd,htop,he,hv⟩ := Mask.build ht x y
  refine ⟨J,hj'.trans hk,hj,?_⟩
  intro z hc
  let G : F[X] := ∏ v ∈ E, (X-C v)
  have hg : G.natDegree = E.card := by
    simp [G,natDegree_prod_of_monic,monic_X_sub_C]
  have hm : G.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hy : G.coeff E.card = 1 := hg ▸ hm.coeff_natDegree
  have ha : Compatible S x y (fun i => C (z i) * (G * W i)) := by
    intro i hi j hj hij
    have hw := he i j _ (h.agree hi hj hij)
    simp only [eval_mul,eval_C,← hw]
    by_cases hz : z i = z j
    · rw [hz]
    rcases hc i hi j hj hz with hh | hh
    · have h0 : G.eval (slope x y i j) = 0 := by
        unfold G
        rw [eval_prod]
        exact prod_eq_zero hh (by simp)
      simp [h0]
    simp [hv i _ hh]
  obtain ⟨H,hH,hh⟩ := leading (k:=E.card+k) h ha
    (fun i _ => (natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add hg.le (hd i))))
  refine ⟨H,hH.trans (Nat.add_le_add_left hk _),?_⟩
  intro i hi
  rw [hh _ hi,coeff_C_mul,coeff_mul_add_eq_of_natDegree_le hg.le (hd i),hy,one_mul,htop]

theorem interpolate_almost (h : Regular S x y) (hc : AlmostCovers S x y z E R)
    (ht : 2 * R.card < (t+1)*(t+2)) :
    ∃ H J : F[X], H.natDegree ≤ E.card+t ∧ J.natDegree ≤ t ∧ J ≠ 0 ∧
      ∀ i ∈ S, H.eval (x i) = z i * J.eval (x i) := by
  obtain ⟨J,hJ,hJ',hu⟩ := common_mask (E:=E) h ht
  obtain ⟨H,hH,hv⟩ := hu z hc
  exact ⟨H,J,hH,hJ,hJ',hv⟩

theorem interpolate_indicators (h : Regular S x y) (hc : AlmostCovers S x y z E R)
    (ht : 2 * R.card < (t+1)*(t+2)) :
    ∃ J : F[X], J.natDegree ≤ t ∧ J ≠ 0 ∧ ∀ a ∈ S.image z, ∃ H : F[X],
      H.natDegree ≤ E.card+t ∧ ∀ i ∈ S, H.eval (x i) = if a = z i then J.eval (x i) else 0 := by
  obtain ⟨J,hJ,hJ',hu⟩ := common_mask (E:=E) h ht
  refine ⟨J,hJ,hJ',?_⟩
  intro a _
  let w : ι → F := fun i => if a = z i then 1 else 0
  have hw : AlmostCovers S x y w E R := by
    intro i hi j hj hh
    exact hc i hi j hj (fun he => hh (by simp only [w,he]))
  obtain ⟨H,hH,hv⟩ := hu w hw
  refine ⟨H,hH,?_⟩
  intro i hi
  rw [hv i hi]
  by_cases he : a = z i <;> simp [w,he]

end Directions.MarkedSlope
