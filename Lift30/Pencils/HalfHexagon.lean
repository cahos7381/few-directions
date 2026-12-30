/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfFrame

/-!
# The six reduced outputs form a complete coset of the sixth roots
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}
    {i j k l r s : ι} {t : ℂ}

structure Block (T : Finset ι) (Y : ι → ℂ) (m : ℕ) (t : ℂ) (i j k : ι) : Prop where
  hi : i∈T
  hj : j∈T
  hk : k∈T
  hij : i≠j
  hik : i≠k
  hjk : j≠k
  ei : Y i^m=t
  ej : Y j^m=t
  ek : Y k^m=t

theorem block_of_card (h : (halfClass T Y m t).card=3) :
    ∃ i j k, Block T Y m t i j k ∧ halfClass T Y m t={i,j,k} := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp
    (show 2<(halfClass T Y m t).card by omega)
  refine ⟨a,b,c,⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1,(mem_filter.mp hc).1,hab,hac,hbc,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption
  simp [h,hab,hac,hbc]

namespace Frame
variable (h : Frame v T X Y m)
include h

theorem signed_class (hi : i∈T) : (Y i^(m+2))^m=Y i^m := by
  have hu : (Y i^m)^2=1 := by
    rw [←pow_mul,mul_comm,(mem_roots h.pos).mp (h.hy _ hi)]
  rw [←pow_mul,mul_comm,pow_mul,pow_add,hu,mul_one]
  rcases Polar.half_sign h.odd.pos (h.hy _ hi) with e|e
  · rw [e,one_pow]
  rw [e,h.odd.neg_one_pow]

theorem positive (hi : i∈T) (he : Y i^m=1) : red v (Y i^(m+2))=red v (Y i)^2 := by
  rw [pow_add,he,one_mul,red_pow (h.uy hi)]

theorem negative (hi : i∈T) (he : Y i^m= -1) : red v (Y i^(m+2))= -red v (Y i)^2 := by
  rw [pow_add,he,neg_one_mul,red_neg (by rw [map_pow,h.uy hi,one_pow]),red_pow (h.uy hi)]

theorem block (a : Block T Y m t i j k) : Block T (fun r => Y r^(m+2)) m t i j k :=
  ⟨a.hi,a.hj,a.hk,a.hij,a.hik,a.hjk,(h.signed_class a.hi).trans a.ei,
    (h.signed_class a.hj).trans a.ej,(h.signed_class a.hk).trans a.ek⟩

theorem trio (a : Block T Y m t i j k) : Trio (red v (Y i)) (red v (Y j)) (red v (Y k)) :=
  ⟨fun e => a.hij (h.hj a.hi a.hj e),fun e => a.hik (h.hj a.hi a.hk e),
    fun e => a.hjk (h.hj a.hj a.hk e)⟩

theorem signed (a : Block T Y m 1 i j k) (b : Block T Y m (-1) l r s) :
    Signed (red v (Y i)) (red v (Y j)) (red v (Y k)) (red v (Y l)) (red v (Y r)) (red v (Y s)) := by
  have hp {u} (hu : u∈T) (he : Y u^m= -1) :
      Ratio (red v (Y i)) (red v (Y j)) (red v (Y k)) (red v (Y u))
        (red v (Y i)^2) (red v (Y j)^2) (red v (Y k)^2) (-red v (Y u)^2) := by
    rw [←h.positive a.hi a.ei,←h.positive a.hj a.ej,←h.positive a.hk a.ek,←h.negative hu he]
    exact h.ratio a.hi a.hj a.hk hu (by rintro rfl;rw [a.ei] at he;norm_num at he) a.hjk
  exact ⟨hp b.hi b.ei,hp b.hj b.ej,hp b.hk b.ek⟩

theorem sixth (hp : (halfClass T Y m 1).card=3) (hn : (halfClass T Y m (-1)).card=3) :
    ∃ i∈T, ∀ j∈T,red v (Y j)^6=red v (Y i)^6 := by
  obtain ⟨a,b,c,p,h₁⟩ := block_of_card hp
  obtain ⟨d,e,f,n,h₂⟩ := block_of_card hn
  have p' := h.moved.trio (h.block p)
  have n' := h.moved.trio (h.block n)
  have h' := h.moved.signed (h.block p) (h.block n)
  simp only [h.positive p.hi p.ei,h.positive p.hj p.ej,h.positive p.hk p.ek,
    h.negative n.hi n.ei,h.negative n.hj n.ej,h.negative n.hk n.ek] at p' n' h'
  obtain ⟨hb,hc,hd,he,hf⟩ := hexagon (odd_char h.two) (h.trio p) (h.trio n) p' n' (h.signed p n) h'
  refine ⟨a,p.hi,fun j hj => ?_⟩
  rw [show (6:ℕ)=3*2 by decide,pow_mul,pow_mul]
  rcases Polar.half_sign h.odd.pos (h.hy _ hj) with hs|hs
  · have hj' : j∈halfClass T Y m 1 := mem_filter.mpr ⟨hj,hs⟩
    simp only [h₁,mem_insert,mem_singleton] at hj'
    rcases hj' with rfl|rfl|rfl <;> simp only [hb,hc]
  have hj' : j∈halfClass T Y m (-1) := mem_filter.mpr ⟨hj,hs⟩
  simp only [h₂,mem_insert,mem_singleton] at hj'
  rcases hj' with rfl|rfl|rfl <;> simp only [hd,he,hf,neg_sq]

end Frame
end Residue
end HalfFan

end Directions.BandGap.Lift

