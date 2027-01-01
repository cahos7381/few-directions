/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedLift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! From power coordinates to generators of the full lattice. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

namespace SplitAxis

open Shape
variable {a u x : ℂ} {g : Fin d → ℂ}

open Toric.Basis

variable {e : ℕ} {v : Fin e → ℂ} {E : Finset (Grid e)}

theorem add (hv : ∀ i,v i≠0) (a b : Grid e) :
    mono v (a+b)=mono v a*mono v b := by
  simp only [mono,Pi.add_apply,zpow_add₀ (hv _),prod_mul_distrib]

theorem unique (hin : Function.Injective (mono v)) (hm : 0<m)
    {a b : Grid e} (he : (mono v a)^m = (mono v b)^m) : a=b := by
  rw [←mono_nsmul,←mono_nsmul] at he
  have hab := hin he
  funext i
  have h := congrFun hab i
  simp only [Pi.smul_apply,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by positivity : (m:ℤ)≠0) h

theorem full (hv : ∀ i,v i≠0) (hin : Function.Injective (mono v)) (hq : ∀ i, v i ∈ generated L) (hm : 0<m)
    (hB : ∀ x∈L, ∃ b∈E, x^m = (mono v b)^m) :
    AddSubgroup.closure (E : Set (Grid e)) = ⊤ := by
  let U := AddSubgroup.closure (E : Set (Grid e))
  have hall (x : ℂ) (hx : x∈generated L) : ∃ b ∈ U, x^m = (mono v b)^m := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx|hx
      · obtain ⟨b,hb,hu⟩ := hB x hx
        exact ⟨b,AddSubgroup.subset_closure hb,hu⟩
      obtain ⟨b,hb,hu⟩ := hB x⁻¹ (Set.mem_inv.mp hx)
      exact ⟨-b,U.neg_mem (AddSubgroup.subset_closure hb),by
        rw [mono_neg,inv_pow,←hu,inv_pow,inv_inv]⟩
    | one => exact ⟨0,U.zero_mem,by rw [mono_zero]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,hu⟩ := hx
      obtain ⟨b,hb,hvb⟩ := hy
      exact ⟨a+b,U.add_mem ha hb,by rw [add hv,mul_pow,mul_pow,hu,hvb]⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,h⟩ := hall _ (mono_mem hq a)
  rw [unique hin hm h]
  exact hb

theorem phase (hv : ∀ i,v i≠0) (hq : ∀ i, v i ∈ generated L)
    (hp : ∀ x ∈ generated L, x^m=1 → x^f=1)
    {x : ℂ} (hx : x∈L) {b : Grid e} (he : x^m = (mono v b)^m) :
    ∃ τ : ℂ, τ^f=1 ∧ x = τ*mono v b := by
  have hn : mono v b ≠ 0 := prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hv i)
  refine ⟨x/mono v b,hp _ ?_ ?_,(div_mul_cancel₀ _ hn).symm⟩
  · rw [div_eq_mul_inv]
    exact mul_mem (gen hx) (inv_mem (mono_mem hq b))
  rw [div_pow,he,div_self (pow_ne_zero _ hn)]

theorem assemble (h₁ : 1∈L) (hL : ∀ x∈L,x≠0)
    (hu : u≠0) (hi : Infinite u) (ha : IsAlgebraic ℚ u)
    (hq : AlgebraicIndependent ℚ⟮u⟯ q)
    (hg : ∀ i,axes u q i∈generated L) (hm : 0<m)
    (hp : ∀ x∈L,∃ c : Grid (d+1),x^m=(mono (axes u q) c)^m) :
    ∃ f : ℕ,∃ B : Finset (Grid (d+1)),Coordinates L u q f B := by
  have hv : ∀ i,axes u q i≠0 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [axes] using hu
    | succ i => simpa [axes] using (hq.transcendental i).ne_zero
  have hin : Function.Injective (mono (axes u q)) := mono_axis_inj hu hi hq
  obtain ⟨f,hf,hroot,hft⟩ := Toric.Basis.phases L hm
  choose! z hz using hp
  let B := L.image z
  have hB (x : ℂ) (hx : x∈L) : ∃ b∈B,x^m=(mono (axes u q) b)^m :=
    ⟨z x,mem_image_of_mem z hx,hz x hx⟩
  refine ⟨f,B,hL,hq,hi,hu,ha,hg,hf,hroot,?_,full hv hin hg hm hB,?_,?_⟩
  · obtain ⟨b,hb,he⟩ := hB 1 h₁
    rw [←mono_zero (axes u q)] at he
    exact unique hin hm he ▸ hb
  · intro x hx
    obtain ⟨b,hb,he⟩ := hB _ hx
    exact ⟨b,hb,phase hv hg hft hx he⟩
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact ⟨x,hx,phase hv hg hft hx (hz x hx)⟩

end SplitAxis

end Mixed

end ComplexGap

end Directions.Critical
