module

public import Directions.NearMinimum.LowRowsCube

/-!
# Opposites and equal products of pairs on the circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {L S U₀ : Finset ℂ} {p q f g e y₁ z₁ w₁ x₁ t₁ H μ : ℂ}

theorem expansion (hs : S.card=4) (hu : ∀ z∈S, ‖z‖=1) (hx : p∈S) :
    ∃ y∈S, ∃ z∈S, ∃ w∈S, total S=p+(y+(z+w)) ∧ detSet S=p*(y*(z*w)) ∧
      detSet S*conj (total S)=p*y*z+p*y*w+p*z*w+y*z*w := by
  have he := card_erase_add_one hx
  obtain ⟨y,z,w,hyz,hyw,hzw,hq⟩ := card_eq_three.mp (show (S.erase p).card=3 by omega)
  have him : insert p ({y,z,w} : Finset ℂ)=S := by rw [←hq,insert_erase hx]
  have hp' := notMem_erase p S
  rw [hq] at hp'
  simp only [mem_insert,mem_singleton,not_or] at hp'
  obtain ⟨hpy,hpz,hpw⟩ := hp'
  have ha : total S=p+(y+(z+w)) := by simp [total,←him,hpy,hpz,hpw,hyz,hyw,hzw]
  have hb : detSet S=p*(y*(z*w)) := by simp [detSet,←him,hpy,hpz,hpw,hyz,hyw,hzw]
  have hc : detSet S*conj (total S)=p*y*z+p*y*w+p*z*w+y*z*w := by
    rw [ha,hb]
    exact conjugate_sum (hu p hx) (hu y (by simp [←him])) (hu z (by simp [←him]))
      (hu w (by simp [←him]))
  exact ⟨y,by simp [←him],z,by simp [←him],w,by simp [←him],ha,hb,hc⟩

theorem neg_mem (hs : S.card=4) (hu : ∀ z∈S, ‖z‖=1) (hz : total S=0) (hx : p∈S) :
    -p∈S := by
  obtain ⟨y,hy,z,hz',w,hw,ha,-,hc⟩ := expansion hs hu hx
  rw [hz,map_zero,mul_zero] at hc
  rw [ha] at hz
  have he : (p+y)*(p+z)*(p+w)=0 := by linear_combination p^2*hz-hc
  simp only [mul_eq_zero] at he
  rcases he with (h|h)|h
  · rwa [neg_eq_of_add_eq_zero_right h]
  · rwa [neg_eq_of_add_eq_zero_right h]
  rwa [neg_eq_of_add_eq_zero_right h]

theorem opposite (hs : S.card=4) (hu : ∀ z∈S, ‖z‖=1) (hz : total S=0) :
    ∃ x∈S, -x∈S := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
  exact ⟨x,hx,neg_mem hs hu hz hx⟩

theorem mate (hs : S.card=4) (hu : ∀ z∈S, ‖z‖=1) (h₂ : detSet S=μ^2)
    (h₃ : detSet S*conj (total S)=μ*total S) (hx : p∈S) :
    ∃ y∈S, p*y=μ := by
  obtain ⟨y,hy,z,hz,w,hw,ha,hb,hc⟩ := expansion hs hu hx
  rw [hc,ha] at h₃
  rw [hb] at h₂
  have hf : (p*y-μ)*(p*z-μ)*(p*w-μ)=0 := by
    linear_combination (p^2+μ)*h₂-μ*p*h₃
  simp only [mul_eq_zero,sub_eq_zero] at hf
  rcases hf with (h|h)|h
  · exact ⟨y,hy,h⟩
  · exact ⟨z,hz,h⟩
  exact ⟨w,hw,h⟩

end CompleteViews.Floor

end Directions
