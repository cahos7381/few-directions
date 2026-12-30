module

public import Addenda.Configurations.PeriodRangeSeeds

/-!
# Linearized ties at an arbitrary real scale on any finite label set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

def obeys (a : ι) (f g : ι → ℝ) (c : ℝ) :=
  g a=0 ∧ ∀ i j k l (t : ℤ), |t|≤2 → f i+f j=f k+f l+t → g i+g j=g k+g l+t*c

def space (a : ι) (f : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {g | obeys a f g 0}
  zero_mem' := ⟨rfl,fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro g y ⟨ha,hb⟩ ⟨hc,hd⟩
    refine ⟨by simp [ha,hc],fun i j k l t ht he => ?_⟩
    simp only [Pi.add_apply]
    linarith [hb i j k l t ht he,hd i j k l t ht he]
  smul_mem' := by
    rintro c g ⟨ha,hb⟩
    refine ⟨by simp [ha],fun i j k l t ht he => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * hb i j k l t ht he

def dim (a : ι) (f : ι → ℝ) := Module.finrank ℝ (space a f)

theorem obeys.add {b : ℝ} (hg : obeys a f g c) (hy : obeys a f y b) :
    obeys a f (g+y) (c+b) := by
  refine ⟨by simp [hg.1,hy.1],fun i j k l t ht he => ?_⟩
  simp only [Pi.add_apply]
  linarith [hg.2 i j k l t ht he,hy.2 i j k l t ht he]

theorem obeys.scale (hg : obeys a f g c) (b : ℝ) : obeys a f (b • g) (b*c) := by
  refine ⟨by simp [hg.1],fun i j k l t ht he => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination b * hg.2 i j k l t ht he

theorem integer_ties {z : ι → ℤ} :
    tied a f N z ↔ obeys a f (fun i => (z i:ℝ)) N := by
  constructor
  · intro h
    refine ⟨by simp [h.1],fun i j k l t ht he => ?_⟩
    have hw := h.2 i j k l t ht he
    unfold slack rise at hw
    dsimp only
    exact_mod_cast (show z i+z j=z k+z l+t*N by linarith)
  intro h
  dsimp only [obeys] at h
  refine ⟨by exact_mod_cast h.1,fun i j k l t ht he => ?_⟩
  have hw : z i+z j=z k+z l+t*N := by exact_mod_cast h.2 i j k l t ht he
  unfold slack rise
  linarith

theorem obeys.reindex (h : obeys a f g c) (e : κ ≃ ι) (he : e b=a) :
    obeys b (f ∘ e) (g ∘ e) c :=
  ⟨by rw [Function.comp_apply,he,h.1],fun _ _ _ _ _ ht hr => h.2 _ _ _ _ _ ht hr⟩

end PeriodRange

end Directions
