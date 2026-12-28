module

public import Directions.NearMinimum.ShortRowsKneser

/-!
# A large row class with a small record set has a single orbit of first vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem products_sub : products c I T e₀ ⊆ starts c I T e₀ * points c := by
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  obtain ⟨⟨i,p⟩,hs,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hp,hn⟩ := at_row.mp hs
  have he' : profile c (T i)=e₀ := (reading c (cfg.proper _ hi) hp hn).symm.trans he
  change c.dir (code ((T i).a-p)) ∈ _
  rw [c.prod _ (cfg.proper _ hi).1 _ hp (Tri.outside hn).1.symm]
  exact mul_mem_mul (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he'⟩,rfl⟩)
    (mem_image_of_mem c.point hp)

theorem orbit_hull (hsq : SquareBound G) (hi : 2*s+19 ≤ (flock c I T e₀).card)
    (hc : (bucket c I T e₀).card ≤ P.card+s) :
    ∃ H Y, Hull (starts c I T e₀) (points c) (products c I T e₀) H Y := by
  have ha := flock_le cfg c e₀
  rw [←starts_size cfg] at hi
  rw [←products_size cfg,←points_size c] at hc
  have hr := ((supports cfg c e₀).cover hsq).recover (s:=s+3) (by omega) (by omega)
  exact fill_hull (card_pos.mp (by rw [points_size]; rw [starts_size cfg] at hi;omega))
    (by omega : 2*s < (starts c I T e₀).card)
    (Subset.antisymm (products_sub cfg c) hr) hc

theorem one_class (hn : 2*s+10<P.card) (hc : (colors P I T).card ≤ P.card+s)
    (hi : i ∈ I) : labels c I T = {profile c (T i)} := by
  have h₁ : (labels c I T).card*(P.card-3) ≤ P.card+s := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    apply le_trans _ hc
    rw [color_sum cfg c]
    exact sum_le_sum (fun e he => Nat.sub_le_iff_le_add.mpr (bucket_le cfg c he))
  have h₂ : (labels c I T).card≤1 := by
    by_contra! he
    have := (Nat.mul_le_mul_right (P.card-3) he).trans h₁
    omega
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_image_of_mem _ hi))
    (by rwa [card_singleton])).symm

theorem single (hn : 2*s+10<P.card) (hc : (colors P I T).card ≤ P.card+s)
    (hi : i ∈ I) :
    flock c I T (profile c (T i))=I ∧ bucket c I T (profile c (T i))=colors P I T := by
  have hh := one_class cfg c hn hc hi
  have he (j) (hj : j ∈ I) : profile c (T j)=profile c (T i) :=
    mem_singleton.mp (hh ▸ (show profile c (T j) ∈ labels c I T from mem_image_of_mem _ hj))
  refine ⟨filter_true_of_mem he,filter_true_of_mem ?_⟩
  intro w hw
  obtain ⟨⟨j,p⟩,hj,rfl⟩ := mem_image.mp hw
  obtain ⟨hj,hp,hp'⟩ := at_row.mp hj
  exact (reading c (cfg.proper _ hj) hp hp').trans (he _ hj)


end Board

end CompleteViews

end Directions
