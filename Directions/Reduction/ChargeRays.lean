module

public import Directions.Reduction.ChargeFans

/-!
# Both open rays of each central direction are populated
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

variable {t : ℝ}

def front (V : Finset ℂ) (o : ℂ) (t : ℝ) (d : ℂ) :=
  (arm V o d).filter fun x => 0 < loc t o x

def back (V : Finset ℂ) (o : ℂ) (t : ℝ) (d : ℂ) :=
  (arm V o d).filter fun x => ¬ 0 < loc t o x

theorem mass_split (V : Finset ℂ) (w : ℂ → ℕ) (o : ℂ) (t : ℝ) (d : ℂ) :
    (∑ x∈front V o t d, w x) + (∑ x∈back V o t d, w x) = mass V w o d :=
  sum_filter_add_sum_filter_not _ (fun x => 0 < loc t o x) w

theorem separates.back_neg (hs : separates V t) (ho : o∈V) (hx : x∈back V o t d) :
    loc t o x < 0 := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact lt_of_le_of_ne (le_of_not_gt hh) (hs.loc_ne ho hx)

theorem separates.both (hs : separates V t) (ho : o∈V) (hp : opposed V o)
    (hd : d∈spokes V o) : (front V o t d).Nonempty ∧ (back V o t d).Nonempty := by
  obtain ⟨x,hx⟩ := arm_nonempty hd
  obtain ⟨hx',hne,hc⟩ := mem_arm.mp hx
  obtain ⟨y,hy,r,hr,h⟩ := hp x hx' hne
  have hy' : y∈arm V o d := by
    refine mem_arm.mpr ⟨hy,sub_ne_zero.mp ?_,?_⟩
    · rw [h]
      exact smul_ne_zero hr.ne (sub_ne_zero.mpr hne)
    rw [h,code_smul _ hr.ne,hc]
  have he : loc t o y = r * loc t o x := by rw [loc,loc,h,coord_scale]
  rcases (hs.loc_ne ho hx).lt_or_gt with h₁|h₁
  · have h₂ := he.symm ▸ mul_pos_of_neg_of_neg hr h₁
    exact ⟨⟨y,mem_filter.mpr ⟨hy',h₂⟩⟩,⟨x,mem_filter.mpr ⟨hx,h₁.not_gt⟩⟩⟩
  have h₂ : loc t o y < 0 := by rw [he];exact mul_neg_of_neg_of_pos hr h₁
  exact ⟨⟨x,mem_filter.mpr ⟨hx,h₁⟩⟩,⟨y,mem_filter.mpr ⟨hy',h₂.not_gt⟩⟩⟩

theorem separates.front_inj (hs : separates V t) (o d : ℂ) :
    Set.InjOn (fun y => |loc t o y|) (↑(front V o t d) : Set ℂ) := by
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  dsimp only at he
  rw [abs_of_pos hx',abs_of_pos hy'] at he
  exact hs.inj o (mem_arm.mp hx).1 (mem_arm.mp hy).1 he

theorem separates.back_inj (hs : separates V t) (o d : ℂ) :
    Set.InjOn (fun y => |loc t o y|) (↑(back V o t d) : Set ℂ) := by
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  dsimp only at he
  rw [abs_of_nonpos (le_of_not_gt hx'),abs_of_nonpos (le_of_not_gt hy'),neg_inj] at he
  exact hs.inj o (mem_arm.mp hx).1 (mem_arm.mp hy).1 he

end Charge
end Directions
