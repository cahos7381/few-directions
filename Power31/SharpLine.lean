/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerCases
public import Lift30.Incidence.CapSharpSteps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

/-! A diameter with as many points as the principal alternative permits. -/

open CapSharp

structure Diameter (P X : Finset ℂ) (h j : ℕ) : Prop where
  symm : SymmetricAtZero P
  nz : 0 ∉ P
  size : P.card = h+2*j
  count : (lines P).card ≤ (j+1)*h+j^2
  bound : LineBound P (2*j+2)
  sub : X ⊆ P
  axis : ∀ x ∈ X, x.im = 0
  axis_size : X.card = 2*j+2

variable {P X : Finset ℂ} {h j D n : ℕ}

theorem Diameter.grow (g : Diameter P X h j) :
    ∃ Q Y, Diameter Q Y h (j+1) := by
  obtain ⟨r,hr⟩ := Finset.exists_notMem (insert 0 (P.image Complex.re))
  let x : ℂ := r
  have hz : x ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [x] at hh
    exact hr (hh ▸ mem_insert_self ..)
  have hp : x ∉ P := fun hx => hr (mem_insert_of_mem
    (show r ∈ P.image Complex.re from mem_image.mpr ⟨x,hx,rfl⟩))
  have hn : -x ∉ insert x P := by
    intro hn
    rcases mem_insert.mp hn with he|he
    · exact hz (neg_eq_self.mp he)
    exact hp (by simpa using g.symm _ he)
  have hy : x ∉ X := fun hx => hp (g.sub hx)
  have ht : -x ∉ insert x X := fun hx => hn (insert_subset_insert _ g.sub hx)
  refine ⟨insert (-x) (insert x P),insert (-x) (insert x X),?_,?_,?_,?_,?_,
    insert_subset_insert _ (insert_subset_insert _ g.sub),?_,?_⟩
  · intro y hy
    simp only [mem_insert] at hy ⊢
    rcases hy with rfl|rfl|hy
    · simp
    · exact Or.inl rfl
    exact Or.inr (Or.inr (g.symm _ hy))
  · simp [g.nz,hz.symm,Ne.symm (neg_ne_zero.mpr hz)]
  · rw [card_insert_of_notMem hn,card_insert_of_notMem hp,g.size]
    omega
  · refine (step g.symm g.nz hz hp).1.trans ?_
    rw [g.size]
    nlinarith only [g.count]
  · exact ((g.bound.insert_point x).insert_point (-x)).weaken (by omega)
  · intro y hy
    simp only [mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · simp [x]
    · rfl
    exact g.axis _ hy
  rw [card_insert_of_notMem ht,card_insert_of_notMem hy,g.axis_size]
  omega

theorem diameter (hh : 4 ≤ h) (he : Even h) (j : ℕ) :
    ∃ P X, Diameter P X h j := by
  induction j with
  | succ j ih =>
    obtain ⟨P,X,h⟩ := ih
    exact h.grow
  | zero =>
    have h₀ : 0 < h := by omega
    have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit h₀ hx
    have hs : SymmetricAtZero (roots h) := by
      intro x hx
      rwa [mem_roots h₀,he.neg_pow,←mem_roots h₀]
    have ht := OneLayer.of_dense h₀ (Subset.refl (roots h)) (by rw [card_roots h₀];omega)
    refine ⟨roots h,{1,-1},hs,fun hz => unit_ne (hu 0 hz) rfl,by simp [card_roots h₀],
      by simp [card_lines,ht.card h₀], LineBound.of_general hu.general,
      insert_subset (one_mem_roots h₀) (singleton_subset_iff.mpr (hs _ (one_mem_roots h₀))),
      ?_,?_⟩
    · simp
    exact card_pair (by norm_num : (1:ℂ) ≠ -1)

theorem Diameter.complete (g : Diameter P X h j) (hl : h+2*j ≤ n) (hu : n ≤ h+2*j+1)
    (hn : 2*j+3 ≤ n) :
    ∃ Q : Finset ℂ, Q.card = n ∧ (slopes Q).card ≤ (j+1)*n ∧
      LineBound Q (2*j+3) ∧ ∃ Y ⊆ Q, Collinear ℝ (Y : Set ℂ) ∧ Y.card = 2*j+3 := by
  have hz : 0 ∉ X := fun hx => g.nz (g.sub hx)
  have hs : (insert 0 X).card = 2*j+3 := by rw [card_insert_of_notMem hz,g.axis_size]
  obtain ⟨Q,hX,hP,hQ⟩ := exists_subsuperset_card_eq (insert_subset_insert 0 g.sub)
    (hs.le.trans hn) (by rw [card_insert_of_notMem g.nz,g.size];exact hu)
  refine ⟨Q,hQ,?_,(g.bound.insert_point 0).mono hP,_,hX,?_,hs⟩
  · rw [card_slopes,card_lines]
    refine (card_le_card (codes_mono hP)).trans ?_
    rw [center_codes g.symm g.nz,←card_lines]
    exact g.count.trans (by nlinarith only [Nat.mul_le_mul_left (j+1) hl,Nat.zero_le j])
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨0,1,?_⟩
  intro z hz
  have hi : z.im = 0 := by
    rcases mem_insert.mp hz with rfl|hz
    · rfl
    exact g.axis _ hz
  refine ⟨z.re,?_⟩
  change z = z.re • (1:ℂ) + 0
  exact Complex.ext (by simp) (by simp [hi])

/-- For every sufficiently large size, the last bounded line multiplicity
is attained. The points added to the regular polygon all lie on one diameter. -/
theorem sharp_line (hd : 1 ≤ D) (hn : 2*D+2 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ (slopes P).card ≤ D*n ∧
      LineBound P (2*D+1) ∧ ∃ X ⊆ P, Collinear ℝ (X : Set ℂ) ∧ X.card = 2*D+1 := by
  let j := D-1
  have hj : D = j+1 := by unfold j;omega
  let h := n-2*j-n%2
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  obtain ⟨P,X,hP⟩ := diameter (h:=h) (by unfold h;omega) he j
  have hh := hP.complete (n:=n) (by unfold h;omega) (by unfold h;omega) (by omega)
  rwa [←hj,show 2*j+3=2*D+1 by omega] at hh

end Directions.BandGap.Lift.Power
