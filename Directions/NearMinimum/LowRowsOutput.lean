module

public import Directions.NearMinimum.LowRowsEmbed

/-!
# Extracting the occupied and excluded parameters of a single shape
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

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}
variable {S₀ E₀ : Finset (G × G)} {K : ℕ}
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem small_class (hn : 6<P.card) (hc : (colors P I T).card ≤ P.card)
    (hi : i ∈ I) : labels c I T = {profile c (T i)} := by
  have h₁ : (labels c I T).card*(P.card-3) ≤ P.card := by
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

theorem small_single (hn : 6<P.card) (hc : (colors P I T).card ≤ P.card)
    (hi : i ∈ I) :
    flock c I T (profile c (T i))=I ∧ bucket c I T (profile c (T i))=colors P I T := by
  have hh := small_class cfg c hn hc hi
  have he (j) (hj : j ∈ I) : profile c (T j)=profile c (T i) :=
    mem_singleton.mp (hh ▸ (show profile c (T j) ∈ labels c I T from mem_image_of_mem _ hj))
  refine ⟨filter_true_of_mem he,filter_true_of_mem ?_⟩
  intro w hw
  obtain ⟨⟨j,p⟩,hj,rfl⟩ := mem_image.mp hw
  obtain ⟨hj,hp,hp'⟩ := at_row.mp hj
  exact (reading c (cfg.proper _ hj) hp hp').trans (he _ hj)


theorem single_read (hi : i∈I) (hn : 6<P.card)
    (hc : (colors P I T).card ≤ P.card) :
    ∃ A V : Finset G, ∃ W : Finset G, A ⊆ points c ∧ A.card=I.card ∧ V.card=3 ∧
      W.card=(colors P I T).card ∧ (∀ a∈A, ∀ v∈V, v*a∈points c) ∧
      ∀ z, z∈W ↔ ∃ a∈A, ∃ x∈points c, x/a∉V ∧ a*x=z := by
  let e := profile c (T i)
  obtain ⟨hf,hb⟩ := small_single cfg c hn hc hi
  have he : e∈labels c I T := mem_image_of_mem _ hi
  refine ⟨starts c I T e,three e,products c I T e,starts_sub cfg c,?_,effective cfg c he,?_,
    fun _ ha => valid cfg c ha,fun _ => products_exact cfg c _⟩
  · exact (starts_size cfg c).trans (congrArg _ hf)
  exact (products_size cfg c).trans (congrArg _ hb)


end Board

end CompleteViews

end Directions
