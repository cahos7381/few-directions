module

public import Addenda.Angles.AngleFlatThreshold

/-!
# Transferring the tighter period bounds to arbitrary finite labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
open Turn.SmallOrders
variable {κ : Type} {c : κ} {y : κ → ℝ} {e : ι ≃ κ}

theorem same_support (h : same a f c y e) : AngleSieve.support a f=AngleSieve.support c y := by
  ext N
  exact ⟨fun ⟨_,hz⟩ => ⟨_,h.reverse.pull hz⟩,fun ⟨_,hz⟩ => ⟨_,h.pull hz⟩⟩

theorem same_period [Fintype ι] [Fintype κ] (h : same a f c y e) :
    period a f=period c y := by
  apply Nat.dvd_antisymm
  · exact (period_spacing c y).greatest (by rw [←same_support h];exact fun _ => period_dvd)
  exact (period_spacing a f).greatest (by rw [same_support h];exact fun _ => period_dvd)

theorem same_mobile [Fintype ι] [Fintype κ] (h : same a f c y e)
    (hf : AngleGrid.normalized a f) (hy : AngleGrid.normalized c y) :
    mobile a f ↔ mobile c y := by
  rw [escape_iff hf,escape_iff hy,h.eq,Fintype.card_congr e]

theorem numbered [Fintype ι] (a : ι) (f : ι → ℝ) :
    ∃ n,Fintype.card ι=n+1 ∧ ∃ e : ι ≃ Fin (n+1),same a f 0 (f ∘ e.symm) e := by
  obtain ⟨n,hc,e,he⟩ := number a
  exact ⟨n,hc,e,he,by simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
                      exact fun _ _ _ _ _ _ => Iff.rfl⟩

variable [Fintype ι]

theorem half_period (hf : AngleGrid.normalized a f) (hm : mobile a f) :
    2*period a f≤tinyCost (Fintype.card ι) := by
  obtain ⟨n,hc,e,h⟩ := numbered a f
  have hy := normal_up hf h.1
  rw [same_period h,hc,tinyCost,Nat.add_sub_cancel]
  exact mobile_power hy ((same_mobile h hf hy).mp hm)

theorem after_ready (hf : AngleGrid.normalized a f) (hm : mobile a f)
    (hr : ready (Fintype.card ι) N) :
    N∈AngleSieve.spectrum a f ↔ period a f∣N := by
  obtain ⟨n,hc,e,h⟩ := numbered a f
  have hy := normal_up hf h.1
  rw [h.eq,same_period h]
  exact eventually_fin hy ((same_mobile h hf hy).mp hm) (by rwa [hc] at hr)

end AngleFlat

end Directions
