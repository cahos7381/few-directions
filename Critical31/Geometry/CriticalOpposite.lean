/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalEarly

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Opposite singleton rays have equal heights. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

def h (i : ℕ) := value (C.U i) 0

def h' (i : ℕ) := value (C.V i) 0

theorem hmem (hi : i < C.r) : C.h i ∈ C.U i := value_mem (C.fresh hi)

theorem hmem' (hi : i < C.r) : C.h' i ∈ C.V i := value_mem (card_pos.mpr (C.down hi))

theorem hpos (hi : i < C.r) : 0 < C.h i := C.hU _ hi _ (C.hmem hi)

theorem hpos' (hi : i < C.r) : 0 < C.h' i := C.hV _ hi _ (C.hmem' hi)

theorem hbase (hr : 1 < C.r) : C.h 0 = 1 :=
  C.up_eq (C.first_single hr) (C.hmem C.some) C.unit

theorem pull_almost (hr : 1 < C.r) (hi : i < C.r) (hs : C.Thin i) (hu : 0 < u)
    (hh : ∀ x ∈ C.a, C.b i - x/u ∈ C.D) : Almost C.a (2*i) (pull (C.b i) u) := by
  refine ⟨pull_mono _ hu,?_⟩
  rw [←C.prefix_part hi hs]
  apply card_le_card_of_injOn (fun x => C.b i - x/u)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hh _ hx,?_,sub_lt_self _ (div_pos (C.positive _ hx) hu)⟩
    by_contra! hn
    have hg := C.negative_mem hr (hh _ hx) hn
    rw [neg_sub] at hg
    exact he hg
  intro x _ y _ h
  exact (div_left_inj₀ hu.ne').mp (sub_right_inj.mp h)

theorem pull_up (hr : 1 < C.r) (hi : i < C.r) (hs : C.Thin i) :
    Almost C.a (2*i) (pull (C.b i) (C.h i)) :=
  C.pull_almost hr hi hs (C.hpos hi) (fun x hx => C.plus _ hi x hx _ (C.hmem hi))

theorem pull_down (hr : 1 < C.r) (hi : i < C.r) (hs : C.Thin i) :
    Almost C.a (2*i) (pull (C.b i) (C.h' i / C.h' 0)) := by
  apply C.pull_almost hr hi hs (div_pos (C.hpos' hi) (C.hpos' C.some))
  intro x hx
  rw [div_div_eq_mul_div]
  exact C.minus _ hi _ (C.opposite_mem hr (C.hmem' C.some) hx) _ (C.hmem' hi)

theorem adjacent_product (hi : i+1 < C.r) (hs : C.Thin (i+1)) :
    C.h i * C.h (i+1) = C.h' i * C.h' (i+1) := by
  have hi' : i < C.r := by omega
  have h₁ := (C.inside_sat hi).hit _ (C.hmem hi) _ (C.hmem' hi')
  obtain ⟨x,hx,y,hy,he⟩ := (C.inside_sat' hi).repr h₁
  rw [C.down_eq hi (hs _ le_rfl) hx (C.hmem' hi),
      C.up_eq (hs i (by omega)) hy (C.hmem hi'),
      div_eq_div_iff (C.hpos' hi').ne' (C.hpos hi').ne'] at he
  rw [mul_comm,he,mul_comm]

theorem first_opposite (hr : 1 < C.r) : C.h' 0 = 1 := by
  have hs := C.early hr hr (by decide)
  have ht := C.hpos' C.some
  have hu := C.hpos hr
  have hv := C.hpos' hr
  have he := pull_inject C.large (C.bpos (by decide) hr).ne' hu (div_pos hv ht)
    ((C.pull_up hr hr hs).relax (by decide)) ((C.pull_down hr hr hs).relax (by decide))
  rw [eq_div_iff ht.ne'] at he
  have hp := C.adjacent_product (i:=0) hr hs
  rw [C.hbase hr,one_mul] at hp
  change C.h 1 = C.h' 0 * C.h' 1 at hp
  have hh : C.h' 0 * C.h' 0 = 1 := by
    apply mul_left_cancel₀ hu.ne'
    rw [←mul_assoc,he,mul_comm,←hp,mul_one]
  nlinarith

theorem opposite (hr : 1 < C.r) (hi : i < C.r) (hs : C.Thin i) : C.h' i = C.h i := by
  induction i with
  | zero => rw [C.hbase hr,C.first_opposite hr]
  | succ i ih =>
    have he := C.adjacent_product hi hs
    have h : i < C.r := by omega
    rw [ih h (C.thin_mono hs (by omega))] at he
    exact (mul_left_cancel₀ (C.hpos h).ne' he).symm

theorem mix_hit (hr : 1 < C.r) (hi : i < C.r) (hj : j < C.r) (hs : C.Thin i) :
    mix (C.b i) (C.h i) (C.b j) (C.h j) ∈ C.D := by
  rw [mix_swap,←C.opposite hr hi hs]
  exact C.cross _ hj _ hi _ (C.hmem hj) _ (C.hmem' hi)

theorem mix_only (hr : 1 < C.r) (hi : i+1 < C.r) (hs : C.Thin (i+1))
    (hz : z ∈ C.D) (hl : C.b i < z) (hu : z < C.b (i+1)) :
    z = mix (C.b i) (C.h i) (C.b (i+1)) (C.h (i+1)) := by
  have hi' : i < C.r := by omega
  obtain ⟨x,hx,y,hy,he⟩ := C.exact_split hi hz hl hu
  rw [C.down_eq hi' (hs i (by omega)) hx (C.hmem' hi'),C.opposite hr hi' (C.thin_mono hs (by omega)),
      C.up_eq (hs _ le_rfl) hy (C.hmem hi)] at he
  exact he

end Chart

end Directions.Critical
