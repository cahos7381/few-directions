module

public import Directions.Margin.MannRatios

/-!
# Uniform quotient bounds for torsion points in complex hyperplanes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

open Matrix
variable {F : ι → α → ℂ} {R : Fin n → ι} {J : Fin n → α} {d e : α} {i : ι}


theorem force (hh : 0<h) (hf : ∀ v ∈ S, ∀ e, F v e ∈ roots h)
    (hr : ∀ j, R j∈S) (hj : ∀ j, J j≠d) (hm : (frame F R J).det ≠ 0)
    (hk : n+1 ≤ k) (hi : i∈S) (hz : (frame F (head i R) (head d J)).det = 0) :
    ∃ e ≠ d, F i d / F i e ∈
      quotients (univ.image (rest F R (head d J))) (primorial k.factorial) := by
  let C := head d J
  let w := rest F R C
  let f := fun σ : Perm n => F i (C (σ 0)) * w σ
  let T := univ.filter fun σ : Perm n => C (σ 0) = d
  have hw (σ : Perm n) : w σ ∈ roots h :=
    product hh (fun j _ => hf _ (hr j) _)
  have hf' (σ) (_ : σ∈univ) : f σ ∈ roots h := mul_mem_roots hh (hf _ hi _) (hw σ)
  have h₁ : ∑ σ, (sign σ:ℂ)*f σ = 0 := (original F R C i).symm.trans hz
  have h₂ : ∑ σ∈T, (sign σ:ℂ)*f σ ≠ 0 :=
    (pivotal F R hj (F i)).trans_ne (mul_ne_zero (unit_ne (roots_unit hh (hf i hi _))) hm)
  obtain ⟨σ,hσ,τ,hτ,hτ',he⟩ :=
    match_out sign hh (perm_size hk) hf' h₁ (show T⊆univ from subset_univ _) h₂
  have hd : C (σ 0) = d := (mem_filter.mp hσ).2
  refine ⟨C (τ 0),fun e => hτ' (mem_filter.mpr ⟨hτ,e⟩),?_⟩
  unfold f at he
  rw [hd] at he
  exact put (mem_image_of_mem w (mem_univ σ)) (mem_image_of_mem w hτ)
    (unit_ne (roots_unit hh (hw σ))) (unit_ne (roots_unit hh (hw τ)))
    (unit_ne (roots_unit hh (hf _ hi _))) he

theorem cover [Fintype α] {c : α → ℂ} (hh : 0<h)
    (hf : ∀ i ∈ S, ∀ e, F i e ∈ roots h)
    (hz : ∀ i ∈ S, ∑ e, c e * F i e = 0) (hd : c d ≠ 0) :
    ∃ U : Finset ℂ, U.card ≤ capacity (Fintype.card α) ∧
      ∀ i ∈ S, ∃ e ≠ d, F i d / F i e ∈ U := by
  obtain ⟨n,hm,hn⟩ := largest F S d
  have hk := size hm
  obtain ⟨R,J,hr,hj,hdet⟩ := hm
  exact ⟨_,cardinality (rest F R (head d J)) hk,fun i hi =>
    force hh hf hr hj hdet hk hi (zero hz hd hr hj hn hi)⟩

end Mann

end Directions
