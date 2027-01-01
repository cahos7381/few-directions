/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Any.CGAnyBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Short additive strings in simultaneous digit sets, allowing arbitrary collisions. -/

namespace ComplexGap

namespace Two

variable {q x u : ℂ} {d j n H : ℕ} {Y : Finset ℂ}

def Strings (H : ℕ) (Y : Finset ℂ) (u : ℂ) : Prop :=
  ∀ x∈Y, ∃ a<H, ∀ b<H, x+((b:ℂ)-a)*u∈Y

theorem interval_iff : x ∈ Easy.tube (·+u) Y H ↔
    ∃ z∈Y, ∃ i<H, z+(i:ℂ)*u=x := by
  induction H generalizing x with
  | zero => simp [Easy.tube]
  | succ H ih =>
    rw [Easy.tube]
    constructor
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · exact ⟨x,hx,0,by omega,by simp⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,i,hi,rfl⟩ := ih.mp hy
      exact ⟨z,hz,i+1,by omega,by push_cast;ring⟩
    rintro ⟨z,hz,i,hi,rfl⟩
    cases i with
    | zero => exact mem_union_left _ (by simpa using hz)
    | succ i =>
      exact mem_union_right _ (mem_image.mpr ⟨z+(i:ℂ)*u,ih.mpr ⟨z,hz,i,by omega,rfl⟩,
        by push_cast;ring⟩)

theorem Strings.boundary (h : Strings H Y u) :
    H * (Y.image (·+u) \ Y).card ≤ Y.card := by
  let Z := Y.filter (fun z => ∀ i<H, z+(i:ℂ)*u∈Y)
  have he : Y=Easy.tube (·+u) Z H := by
    ext x
    rw [interval_iff]
    constructor
    · intro hx
      obtain ⟨a,ha,hh⟩ := h x hx
      refine ⟨x-(a:ℂ)*u,mem_filter.mpr ⟨?_,?_⟩,a,ha,by ring⟩
      · simpa [sub_eq_add_neg] using hh 0 (by omega)
      intro b hb
      rw [show x-a*u+b*u=x+((b:ℂ)-a)*u by ring]
      exact hh b hb
    rintro ⟨z,hz,i,hi,rfl⟩
    exact (mem_filter.mp hz).2 i hi
  rw [he]
  exact Easy.tube_boundary _ _ _

/-- Sums of independent choices indexed by the vectors. Their values can be dependent. -/
def sums (v : Fin d → ℂ) (Y : Finset ℂ) :=
  univ.image (fun a : Fin d → Y => ∑ i, (a i:ℂ)*v i)

theorem sums_card (v : Fin d → ℂ) (Y : Finset ℂ) : (sums v Y).card ≤ Y.card^d := by
  unfold sums
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

theorem sums_zero (v : Fin d → ℂ) (hy : 0∈Y) : 0∈sums v Y :=
  mem_image.mpr ⟨fun _ => ⟨0,hy⟩,mem_univ _,by simp⟩

theorem sums_strings (v : Fin d → ℂ) (i : Fin d) (h : Strings H Y u) :
    Strings H (sums v Y) (u*v i) := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,hs⟩ := h (a i) (a i).property
  refine ⟨k,hk,?_⟩
  intro b hb
  let z : Y := ⟨_,hs b hb⟩
  let y := Function.update a i z
  refine mem_image.mpr ⟨y,mem_univ _,?_⟩
  have he : ∀ j, (y j:ℂ)*v j = (a j:ℂ)*v j + (if i=j then ((b:ℂ)-k)*(u*v i) else 0) := by
    intro j
    by_cases hij : i=j
    · subst j
      simp only [y,Function.update_self,z,ite_true]
      ring
    simp [y,hij,Ne.symm hij]
  simp_rw [he]
  rw [sum_add_distrib,Fintype.sum_ite_eq]

theorem sums_boundary (v : Fin d → ℂ) (i : Fin d) (q : ℂ) (H : ℕ) (hj : j<n) :
    H * ((sums v (digits H q n)).image (·+q^j*v i) \ sums v (digits H q n)).card ≤
      (sums v (digits H q n)).card :=
  (sums_strings _ _ (fun _ hx => Tower.fibre hx hj)).boundary

end Two

end ComplexGap

end Directions.Critical
