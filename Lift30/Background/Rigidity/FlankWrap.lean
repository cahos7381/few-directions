module

public import Lift30.Background.Rigidity.FlankSeparate

/-!
# Separating the two possible positions of the last sum modulo N
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def Layout (N t b c : ℕ) :=
  2*t-2≤b ∧ b+t≤c ∧ c+t-1≤N ∧ (b+c≤N ∨ N+2*t-2≤b+c)

theorem wrap_needed (ht : 3≤t) (hb : t≤b) (hc : b<c) (hN : c<N)
    (hg : IsPrimitiveRoot g N)
    (hi : Set.InjOn (g^·) (↑(insert (b+c) (Base t b c)) : Set ℕ)) :
    c+t-1≤N ∧ (b+c≤N ∨ N+2*t-2≤b+c) := by
  have hq (i : ℕ) (hx : i∈Base t b c)
      (hy : N+i∈insert (b+c) (Base t b c)) : False := by
    have hv : i=N+i := hi (mem_insert_of_mem hx) hy (by
      change g^i=g^(N+i)
      rw [pow_add,hg.pow_eq_one,one_mul])
    omega
  constructor
  · by_contra! h
    exact hq 1 (base_mem.mpr (by omega)) (mem_insert_of_mem (base_mem.mpr (by omega)))
  by_contra! h
  exact hq (b+c-N) (base_mem.mpr (by omega))
    (mem_insert.mpr (.inl (by omega)))

theorem no_collision (ht : 3≤t) (hh : Layout N t b c) (hg : IsPrimitiveRoot g N) :
    g^(b+c)∉(Base t b c).image (g^·) := by
  obtain ⟨hb,hc,hN,hf⟩ := hh
  intro he
  obtain ⟨j,hj,h⟩ := mem_image.mp he
  have hv := base_mem.mp hj
  have hi : j∈Icc 1 N := mem_Icc.mpr (by omega)
  rcases hf with hn|hn
  · have : j=b+c := inj_interval hg le_rfl hi (mem_Icc.mpr (by omega)) h
    omega
  have ht' : g^(b+c-N)=g^(b+c) := by
    rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),hg.pow_eq_one,inv_one,mul_one]
  have : j=b+c-N := inj_interval hg le_rfl hi (mem_Icc.mpr (by omega)) (h.trans ht'.symm)
  omega

theorem layout_iff (ht : 3≤t) (hb : t≤b) (hc : b<c) (hN : c<N)
    (hg : IsPrimitiveRoot g N) :
    (lines (vertices g t b c)).card=4*t-2 ↔ Layout N t b c := by
  constructor
  · intro ht'
    obtain ⟨h₁,h₂,hi⟩ := (top_iff ht hb hc hN hg).mp ht'
    exact ⟨h₁,h₂,wrap_needed ht hb hc hN hg hi⟩
  intro h
  have ne := no_collision ht h hg
  obtain ⟨h₁,h₂,h₃,-⟩ := h
  have hs : Base t b c⊆Icc 1 N := by
    intro i hi
    rw [base_mem] at hi
    exact mem_Icc.mpr (by omega)
  obtain ⟨-,-,he⟩ := bounded (by omega) hg (inside hc hN hb)
  rw [vertices,he,base_eq ht hb hc,image_insert,card_insert_of_notMem ne,
    card_image_of_injOn ((inj_interval hg le_rfl).mono hs),(base_card ht hb hc).mpr ⟨h₁,h₂⟩]
  omega

theorem Layout.lower (ht : 3≤t) (f : Layout N t b c) : 5*t-4≤N := by
  unfold Layout at f
  omega

end Turn.Flank

end Directions
