/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillRes
public import Lehmer31.ComplexTower.CGTower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! A Garsia separation estimate for any nonzero integral polynomial
vanishing at the chosen multiplier. -/

open Polynomial
open scoped ComplexConjugate

variable {P D : ℤ[X]} {n H : ℕ} {q x y : ℂ} {S R : Multiset ℂ} {t : ℝ}

def wt (z : ℂ) := max 1 ‖z‖

theorem wt_one (z : ℂ) : 1 ≤ wt z := le_max_left ..

theorem wt_pos (z : ℂ) : 0 < wt z := zero_lt_one.trans_le (wt_one _)

theorem wt_bound (z : ℂ) : ‖z‖ ≤ wt z := le_max_right ..

theorem product_upper (R : Multiset ℂ) (ht : 1 ≤ t)
    (hD : ∀ z : ℂ, ‖(complexify D).eval z‖ ≤ t*wt z^n) :
    (R.map (fun z => ‖skip ((complexify D).eval z)‖)).prod ≤
      t^R.card * (R.map wt).prod^n := by
  have h (z : ℂ) (_ : z ∈ R) : ‖skip ((complexify D).eval z)‖ ≤ t*wt z^n := by
    unfold skip
    split
    · rw [norm_one]
      exact one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (wt_one _))
    exact hD z
  have hh := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) h
  rwa [Multiset.prod_map_mul,Multiset.prod_map_pow,Multiset.map_const',
    Multiset.prod_replicate] at hh

theorem complementary (hp : P ≠ 0) (hd : D.natDegree ≤ n) (ht : 1 ≤ t)
    (hD : ∀ z : ℂ, ‖(complexify D).eval z‖ ≤ t*wt z^n)
    (hr : (complexify P).roots=S+R) :
    (S.map wt).prod^n ≤
      (S.map (fun z => ‖skip ((complexify D).eval z)‖)).prod *
        (t^R.card * (complexify P).mahlerMeasure^n) := by
  have hh := res_lower hp hd
  rw [hr,Multiset.map_add,Multiset.prod_add] at hh
  have hs : 0 ≤ (S.map (fun z => ‖skip ((complexify D).eval z)‖)).prod := by
    apply Multiset.prod_nonneg
    intro z hz
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hz
    exact norm_nonneg _
  have hw : 0 ≤ (S.map wt).prod := by
    apply Multiset.prod_nonneg
    intro z hz
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (wt_pos _).le
  have hl := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (product_upper R ht hD) hs) (by positivity))
  have he : (complexify P).mahlerMeasure =
      ‖(complexify P).leadingCoeff‖*((S.map wt).prod*(R.map wt).prod) := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hr,Multiset.map_add,Multiset.prod_add]
    rfl
  rw [he]
  have hu := mul_le_mul_of_nonneg_right hl (pow_nonneg hw n)
  rw [one_mul] at hu
  exact hu.trans_eq (by ring)

theorem digit_difference (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ∃ D : ℤ[X], D.natDegree ≤ n ∧ (complexify D).eval q=x-y ∧
      ∀ z : ℂ, ‖(complexify D).eval z‖ ≤ (n:ℝ)*H*wt z^n := by
  induction n generalizing x y with
  | zero =>
    rw [digits,mem_singleton] at hx hy
    exact ⟨0,by simp [complexify,hx,hy]⟩
  | succ n ih =>
    obtain ⟨i,hi,a,ha,rfl⟩ := digit_mem.mp hx
    obtain ⟨j,hj,b,hb,rfl⟩ := digit_mem.mp hy
    obtain ⟨D,hd,he,hv⟩ := ih ha hb
    let E := C ((i:ℤ)-j)+X*D
    have heval (z : ℂ) :
        (complexify E).eval z = (i:ℂ)-j+z*(complexify D).eval z := by
      simp [complexify,E]
    refine ⟨E,natDegree_add_le_of_degree_le (by rw [natDegree_C];omega)
      (natDegree_mul_le.trans (by rw [natDegree_X];omega)),?_,?_⟩
    · rw [heval,he]
      ring
    intro z
    have ht : ‖(i:ℂ)-(j:ℂ)‖ ≤ (H:ℝ) := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_le]
      have hu : (i:ℝ)<H := by exact_mod_cast hi
      have hv' : (j:ℝ)<H := by exact_mod_cast hj
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
    rw [heval]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    calc
      _ ≤ H*wt z^(n+1)+wt z*((n:ℝ)*H*wt z^n) :=
        add_le_add (ht.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (wt_one _))))
          (mul_le_mul (wt_bound _) (hv z) (norm_nonneg _) (wt_pos _).le)
      _ = _ := by push_cast;ring

theorem conjugate (P : ℤ[X]) (q : ℂ) :
    (complexify P).eval (conj q) = conj ((complexify P).eval q) := by
  have h : (complexify P).map (starRingEnd ℂ) = complexify P := by
    rw [complexify,Polynomial.map_map]
    congr 1
    exact RingHom.ext (fun z => by simp)
  simpa only [h] using eval_map_apply (p:=complexify P) (starRingEnd ℂ) q

theorem root_card (P : ℤ[X]) : (complexify P).roots.card=P.natDegree := by
  rw [←(IsAlgClosed.splits (complexify P)).natDegree_eq_card_roots]
  exact natDegree_map_eq_of_injective (f:=Int.castRingHom ℂ) Int.cast_injective P

theorem diameter (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ‖x-y‖ ≤ (n:ℝ)*H*wt q^n := by
  obtain ⟨_,_,he,h⟩ := digit_difference hx hy
  rw [←he]
  exact h q

theorem separate_one (hp : P ≠ 0) (hq : (complexify P).eval q=0)
    (ht : 1 ≤ (n:ℝ)*H) (hx : x∈digits H q n) (hy : y∈digits H q n) (hne : x≠y) :
    wt q ^ n ≤ ‖x-y‖ * (((n:ℝ)*H)^(P.natDegree-1) * (complexify P).mahlerMeasure^n) := by
  obtain ⟨D,hd,he,hD⟩ := digit_difference hx hy
  have hm : q ∈ (complexify P).roots := (mem_roots (complexify_ne hp)).mpr hq
  obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem hm
  rw [←Multiset.singleton_add] at hr
  have hc : R.card=P.natDegree-1 := by
    have h := root_card P
    rw [hr,Multiset.card_add,Multiset.card_singleton] at h
    omega
  have hl := complementary hp hd ht hD hr
  simpa only [Multiset.map_singleton,Multiset.prod_singleton,he,skip,
    ite_eq_right (sub_ne_zero.mpr hne),hc] using hl

theorem separate_two (hp : P ≠ 0) (hq : (complexify P).eval q=0)
    (hcq : conj q≠q) (ht : 1 ≤ (n:ℝ)*H)
    (hx : x∈digits H q n) (hy : y∈digits H q n) (hne : x≠y) :
    (wt q ^ n)^2 ≤ ‖x-y‖^2 * (((n:ℝ)*H)^(P.natDegree-2) * (complexify P).mahlerMeasure^n) := by
  obtain ⟨D,hd,he,hD⟩ := digit_difference hx hy
  have hm : q ∈ (complexify P).roots := (mem_roots (complexify_ne hp)).mpr hq
  obtain ⟨S,hs⟩ := Multiset.exists_cons_of_mem hm
  have hm' : conj q ∈ S := by
    have h : conj q ∈ (complexify P).roots :=
      (mem_roots (complexify_ne hp)).mpr (by rw [IsRoot.def,conjugate,hq,map_zero])
    rw [hs,Multiset.mem_cons] at h
    exact h.resolve_left hcq
  obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem hm'
  rw [hr,←Multiset.singleton_add,←Multiset.singleton_add,←add_assoc] at hs
  have hc : R.card=P.natDegree-2 := by
    have h := root_card P
    simp only [hs,Multiset.card_add,Multiset.card_singleton] at h
    omega
  have hl := complementary hp hd ht hD hs
  have hw : wt (conj q)=wt q := by simp [wt]
  have hv : conj (x-y) ≠ 0 := (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hne)
  simp only [Multiset.map_add,Multiset.map_singleton,Multiset.prod_add,
    Multiset.prod_singleton,conjugate,he,skip,ite_eq_right (sub_ne_zero.mpr hne),ite_eq_right hv,
    Complex.norm_conj,hw,hc,mul_pow] at hl
  simpa only [sq,mul_pow] using hl

end Directions.Critical.ComplexGap.Fill
