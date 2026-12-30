module

public import Addenda.Configurations.SmallOrderPool

/-!
# Coding an arbitrary labelled angular grid by a single subset of residues
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

variable [NeZero n]

theorem name [Fintype ι] (hf : AngleGrid.normalized a f) (hi : Function.Injective f)
    (hz : onGrid a f N z) (hn : Fintype.card ι=n) :
    ∃ A∈indices n N,∃ e : Fin n ≃ ι,
      same 0 (frac n N A) a f e ∧ ∀ i,pos n A i=natural z (e i) := by
  let A := univ.image (natural z)
  have ha : A∈indices n N := numbered hf hi hz hn
  have hg (i : Fin n) : ∃ u : ι,natural z u=pos n A i := by
    obtain ⟨u,_,hu⟩ := mem_image.mp (show pos n A i∈univ.image (natural z) from pos_mem ha i)
    exact ⟨u,hu⟩
  choose g hg using hg
  have hi' : Function.Injective g := by
    intro i j he
    apply (pos_mono ha).injective
    rw [←hg,←hg,he]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi',(Fintype.card_fin _).trans hn.symm⟩)
  have hp (i : Fin n) : pos n A i=natural z (e i) := (hg i).symm
  have he : frac n N A=fractions N z ∘ e := by
    ext i
    rw [frac,hp,Function.comp_apply,read_nat hf hz]
  refine ⟨A,ha,e,⟨natural_inj hf hi hz ?_,?_⟩,hp⟩
  · rw [←hp,pos_zero ha]
    simp [natural,hz.2.1]
  rw [he]
  intro i j k l t ht
  exact (hz.2.2 (e i) (e j) (e k) (e l) t ht).symm

omit [NeZero n] in
theorem encode_image {z : Q → ℤ} {f : Q → ℝ} {a : Q}
    (hf : AngleGrid.normalized a f) (hz : onGrid a f N z)
    (ha : A∈indices n N) (e : Fin n ≃ Q) (hp : ∀ i,pos n A i=natural z (e i))
    (hu : ∀ i : Q,U i=Copy.point (fractions N z i)) :
    A.image (Residue.vertex N)=Q.image U := by
  have hv (i : Fin n) : Residue.vertex N (pos n A i)=U (e i) := by
    rw [hu,read_nat hf hz,Residue.vertex,hp]
  ext x
  constructor
  · rintro hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl⟩ := (show r∈Set.range (pos n A) by rw [pos_surj ha];exact hr)
    rw [hv]
    exact mem_image_of_mem _ (e i).property
  intro hx
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨_,pos_mem ha (e.symm ⟨u,hu'⟩),?_⟩
  rw [hv,Equiv.apply_symm_apply]

end Turn.SmallOrders

end Directions
