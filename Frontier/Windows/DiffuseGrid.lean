/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseTarget

/-!
# Finite windows containing exceptional speed classes
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

open Sift Escape28.Clock LineBound

variable {q T D : ℕ}

/-- Only collinearities in G must have finite incidence classes. -/
def RayTrace (R : Relation) (S : Finset ℤ) (Q : ℤ → ℂ) (G : Set ℂ) :=
  ∀ ⦃i j k⦄, i ∈ S → j ∈ S → k ∈ S → i ≠ j → i ≠ k →
    code (Q j-Q i) ∈ G → code (Q j-Q i) = code (Q k-Q i) → R i j k

theorem RayTrace.lines {R : Relation} {G : Set ℂ} (ht : RayTrace R S Q G)
    (hs : S ⊆ Tail.axis n) (hi : Set.InjOn Q ↑S) (ho : OpenRays (S.image Q) G B)
    (hl : ∀ {S : Finset ℤ} {Q : ℤ → ℂ}, S ⊆ Tail.axis n →
      Set.InjOn Q ↑S → Trace R S Q → LineBound (S.image Q) B) :
    LineBound (S.image Q) B := by
  intro D hd hc
  by_contra! he
  let U := S.filter fun i => Q i ∈ D
  have hu : U ⊆ S := filter_subset ..
  have hD : D ⊆ U.image Q := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hd hq)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hq⟩,rfl⟩
  have hr : Trace R U Q := by
    intro i j k h₁ h₂ h₃ h₄ h₅ h₆
    refine ht (hu h₁) (hu h₂) (hu h₃) h₄ h₅ ?_ h₆
    by_contra hh
    have h₁' := (mem_filter.mp h₁).2
    apply he.not_ge
    apply le_trans _ (ho _ (hd h₁'))
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hd hx,or_iff_not_imp_left.mpr fun h => ?_⟩
    have hij : Q i ≠ Q j := hi.ne (hu h₁) (hu h₂) h₄
    rw [←(collinear_iff_code hij (Ne.symm h)).mp ?_]
    · exact hh
    apply hc.subset
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl
    · exact h₁'
    · exact (mem_filter.mp h₂).2
    · exact hx
  exact he.not_ge (hl (hu.trans hs) (hi.mono (coe_subset.mpr hu)) hr D hD hc)

theorem TightClasses.ray_grid {R : Relation} (ht : TightClasses R) (q K D : ℕ) :
    ∃ C b : ℕ, ∀ᶠ T in atTop, ∀ {W : Set ℂ} {Q : ℤ → ℂ} {S : Finset ℤ} {X Y : Finset ℂ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {I : Finset (ℕ × ℕ)} {p : ℕ × ℕ → ℂ × ℂ},
      S ⊆ Tail.axis (D*T) → Set.InjOn Q ↑S → RayTrace R S Q W →
      OpenRays (S.image Q) W (((D+1)*T)/(b+1)) → RayFree (S.image Q) W (tests C) →
      X.card ≤ (2*D+1)*T → (∀ i < T, (G i).card ≤ K) → (∀ a ∈ I, a.1 < T) →
      Set.InjOn p ↑I → (∀ a ∈ I, (p a).1 ∈ X ∧ (p a).2 ∈ S.image Q ∧
        GoodColumn Y s (G a.1) (p a).1 (p a).2) → q*I.card < T^2 := by
  let A := 2*D+1
  obtain ⟨C,_,h⟩ := ray_tickets q K A
  let b := (q*A*C + q*A*LineBound.limit 2 C)*(D+1)
  refine ⟨C,b,?_⟩
  have h' := (grows (Nat.succ_pos D)).eventually (ht.lines b)
  filter_upwards [h',eventually_ge_atTop 1]
    with T hline hT W Q S X Y G s I p hS hi hr ho hf hx hg ha hpi he
  have hs : S ⊆ Tail.axis ((D+1)*T) := hS.trans (axis_sub (by rw [add_mul];omega))
  have hsmall (k : ℕ) (hk : k ≤ q*A*C + q*A*LineBound.limit 2 C) : k*((D+1)*T/(b+1)) < T := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (b+1))
    have hu := Nat.mul_le_mul_left k (Nat.mul_div_le ((D+1)*T) (b+1))
    rw [mul_left_comm,←mul_assoc k] at hu
    exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (Nat.mul_le_mul_right (D+1) hk)) hT)
  have hp : (S.image Q).card ≤ A*T := by
    apply (card_image_le.trans (card_le_card hS)).trans
    rw [Tail.size_axis]
    unfold A
    rw [add_mul,one_mul,mul_assoc]
    omega
  rw [←card_image_of_injOn hpi]
  apply h (hr.lines hs hi ho hline) (hsmall _ (Nat.le_add_right ..))
    (hsmall _ (Nat.le_add_left ..)) ho hf hx hp hg (Y:=Y) (s:=s)
  · intro w hw
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨(he a ha').1,(he a ha').2.1⟩
  intro w hw
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
  obtain ⟨z,hz,hg⟩ := (he a ha').2.2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.1.left,hz.1.right⟩,z,hz,
    mem_biUnion.mpr ⟨a.1,mem_range.mpr (ha a ha'),hg⟩⟩

end Directions.BandGap.Lift.Rich
