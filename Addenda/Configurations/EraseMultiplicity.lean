module

public import Addenda.Configurations.EraseParameter

/-!
# Restricting the two parametrizations to the marked vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

variable (g : Grid O (roots h) u h)
include g

theorem three (t : ℂ) :
    (touching h (code u) t first).card =
    3*(through (family (roots h) (code u) first Seven.narrow) t).card := by
  let S := through (family (roots h) (code u) first Seven.narrow) t
  have hr : Set.MapsTo (first (code u)) ↑(touching h (code u) t first) ↑S := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    exact through_mem.mpr ⟨mem_image_of_mem _ ha,hx⟩
  rw [card_eq_sum_card_fiberwise hr]
  have hc (X) (hx : X ∈ S) :
      ((touching h (code u) t first).filter fun a => first (code u) a = X).card = 3 := by
    obtain ⟨hx,ht⟩ := through_mem.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
    have hi : (touching h (code u) t first).filter (fun b => first (code u) b = first (code u) a) =
        (seeds (roots h) (code u) first Seven.narrow).filter
          (fun b => first (code u) b = first (code u) a) := by
      ext b
      simp only [touching,mem_filter]
      grind
    rw [hi,g.first_fibre ha,tri_size (g.nz (mem_seeds.mp ha).1)]
  rw [sum_congr rfl hc,sum_const,smul_eq_mul,mul_comm]

theorem one (t : ℂ) :
    (touching h (code u) t second).card =
    (through (family (roots h) (code u) second Seven.narrow) t).card := by
  rw [through,family,filter_image,card_image_of_injOn]
  · rfl
  intro a ha b hb he
  obtain ⟨q,hp⟩ := g.two (mem_filter.mp ha).1
  have ht := (g.two (mem_filter.mp hb).1).2
  rw [←he] at ht
  exact q.unique (mem_insert_self ..) (by rw [he];exact mem_insert_self ..) hp ht

end Deletion
end Triple

end Trace

end Directions
