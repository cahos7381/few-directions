module

public import Lift30.Background.Orders.OrbitOrders

/-!
# From sets of lines to samples with distinct directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {p q u v t w : ℂ} {h m : ℕ}

/-- One pair of witnesses for each direction in a finite set of lines. -/
theorem representative {T : Finset (Submodule ℝ ℂ)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1) (hd : p^2 ≠ q^2)
    (hT : ↑T ⊆ wheel u p ∩ wheel v q) :
    ∃ (h : ℕ) (x y : Submodule ℝ ℂ → ℂ), Sample T x y p q h ∧ Distinct T x p ∧
    (∀ i ∈ T, (x i)^h = u^h) ∧ (∀ i ∈ T, (y i)^h = v^h) := by
  choose! r hr using fun i (hi : i ∈ T) => (hT hi).1
  choose! s hs using fun i (hi : i ∈ T) => (hT hi).2
  obtain ⟨h,hh,ht⟩ := common_order (T := T) (x := r) (y := s)
    (fun i hi => (hr i hi).1) (fun i hi => (hs i hi).1)
  let x := fun i => u*r i
  let y := fun i => v*s i
  have hx (i) (hi : i ∈ T) : ‖x i‖ = 1 := by
    dsimp only [x]
    rw [norm_mul,hu,roots_unit hh (ht i hi).1,one_mul]
  have hy (i) (hi : i ∈ T) : ‖y i‖ = 1 := by
    dsimp only [y]
    rw [norm_mul,hv,roots_unit hh (ht i hi).2,one_mul]
  have h₁ (i) (hi : i ∈ T) : x i-p ≠ 0 :=
    sub_ne_zero.mpr (fun e => ho (e ▸ hx i hi))
  have h₂ (i) (hi : i ∈ T) : y i-q ≠ 0 :=
    sub_ne_zero.mpr (fun e => ho' (e ▸ hy i hi))
  have hdist : Distinct T x p := by
    intro i hi j hj he
    exact (hr i hi).2.trans (((ray_eq_iff (h₁ i hi) (h₁ j hj)).mpr he).trans (hr j hj).2.symm)
  have he (i) (hi : i ∈ T) : fan p (x i) = fan q (y i) :=
    (ray_eq_iff (h₁ i hi) (h₂ i hi)).mp ((hr i hi).2.symm.trans (hs i hi).2)
  have har : Arcs T x y h := by
    refine ⟨hx,hy,u⁻¹,v⁻¹,inv_ne_zero (unit_ne hu),inv_ne_zero (unit_ne hv),?_⟩
    intro i hi
    simpa only [x,y,inv_mul_cancel_left₀ (unit_ne hu),inv_mul_cancel_left₀ (unit_ne hv)]
      using ht i hi
  refine ⟨h,x,y,⟨hh,?_,?_,har,hp,ho,hq,ho',hd,?_⟩,hdist,?_,?_⟩
  · exact fun i hi j hj e => hdist hi hj (congrArg (fan p) e)
  · exact fun i hi j hj e => hdist hi hj ((he i hi).trans
      ((congrArg (fan q) e).trans (he j hj).symm))
  · exact fun i hi => (rel_iff (hx i hi) (hy i hi) ho ho').mpr (he i hi)
  · intro i hi
    simp only [x,mul_pow,(mem_roots hh).mp (ht i hi).1,mul_one]
  intro i hi
  simp only [y,mul_pow,(mem_roots hh).mp (ht i hi).2,mul_one]

def overlap (A B : Finset ℂ) (p q : ℂ) := A.image (fan p) ∩ B.image (fan q)

theorem vertex_sample {A B : Finset ℂ} (hh : 0 < h) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : A ⊆ layer h u) (hb : B ⊆ layer h v)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1) (hd : p^2 ≠ q^2) :
    ∃ x y : ℂ → ℂ, Sample (overlap A B p q) x y p q h ∧ Distinct (overlap A B p q) x p ∧
    (∀ i ∈ overlap A B p q, x i ∈ A) ∧ (∀ i ∈ overlap A B p q, y i ∈ B) := by
  let T := overlap A B p q
  choose! x hx using fun i (hi : i ∈ T) => mem_image.mp (mem_inter.mp hi).1
  choose! y hy using fun i (hi : i ∈ T) => mem_image.mp (mem_inter.mp hi).2
  have ar : Arcs T x y h := by
    refine ⟨fun i hi => layer_unit hh hu (ha (hx i hi).1),
      fun i hi => layer_unit hh hv (hb (hy i hi).1),u⁻¹,v⁻¹,
      inv_ne_zero (unit_ne hu),inv_ne_zero (unit_ne hv),?_⟩
    intro i hi
    rw [mem_roots hh,mem_roots hh,mul_pow,mul_pow,inv_pow,inv_pow,
      (mem_layer hh (unit_ne hu)).mp (ha (hx i hi).1),(mem_layer hh (unit_ne hv)).mp (hb (hy i hi).1),
      inv_mul_cancel₀ (pow_ne_zero _ (unit_ne hu)),inv_mul_cancel₀ (pow_ne_zero _ (unit_ne hv))]
    exact ⟨rfl,rfl⟩
  refine ⟨x,y,⟨hh,?_,?_,ar,hp,ho,hq,ho',hd,?_⟩,?_,fun i hi => (hx i hi).1,fun i hi => (hy i hi).1⟩
  · exact fun i hi j hj e => (hx i hi).2.symm.trans ((congrArg (fan p) e).trans (hx j hj).2)
  · exact fun i hi j hj e => (hy i hi).2.symm.trans ((congrArg (fan q) e).trans (hy j hj).2)
  · exact fun i hi => (rel_iff (ar.left i hi) (ar.right i hi) ho ho').mpr
      ((hx i hi).2.trans (hy i hi).2.symm)
  exact fun i hi j hj e => (hx i hi).2.symm.trans (e.trans (hx j hj).2)


theorem bounds (a : Sample T x y p q h) (hi : Distinct T x p)
    (hx : ∀ i ∈ T, (x i)^h = u^h) (hy : ∀ i ∈ T, (y i)^h = v^h) :
    T.card ≤ 54 ∧ (delta p q = 0 → T.card ≤ 49) ∧
    (2 < ‖delta p q‖ → T.card ≤ 50) ∧
    (52 < T.card → (v/u)^(2*h) = (-1)^h ∧ ‖delta p q‖ < 2) ∧
    (Splits p q → T.card ≤ 2) ∧
    (Odd h → T.card ≤ 12) ∧ (¬4 ∣ h → T.card ≤ 48) := by
  refine ⟨a.by_directions hi,fun he => a.axial hi (sub_eq_zero.mp he),a.wide hi,
    a.phase hi hx hy,a.split_two,a.odd,?_⟩
  intro hn
  rcases Nat.even_or_odd h with he|ho
  · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
    apply a.twice
    rcases Nat.even_or_odd m with h|h
    · exact (hn (mul_dvd_mul (dvd_refl 2) (even_iff_two_dvd.mp h))).elim
    exact h
  exact (a.odd ho).trans (by decide)

end Torsion

end Directions
