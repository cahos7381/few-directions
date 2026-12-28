module

public import Directions.Conic.LoomChains

/-!
The displacement during a block is controlled by its length.
Crossings whose two endpoint gaps are large can be enlarged by a
whole local chain just using the displacement of one endpoint.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n L H : ℕ}
    {x y z : ℂ} {d : Bool} {E : Finset (ℂ × ℂ)} {e : ℂ × ℂ}

theorem move_step (hp : Regular P) (hx : x ∈ P) (i : ℕ) :
    -1 ≤ step P i x ∧ step P i x ≤ 1 := by
  by_cases h : ∃ y, Edge P i x y
  · obtain ⟨y,hy⟩ := h
    have := (hp.swap hy).1
    omega
  have he : lower P (i+1) x = lower P i x := by
    ext y
    by_cases hy : y ∈ P
    · by_cases hn : y=x
      · simp [lower_iff,hn,precedes_irrefl]
      have ht : tick P y x ≠ i := fun ht => h ⟨y,(show Edge P i y x from ⟨hy,hx,hn,ht⟩).flip⟩
      rw [lower_iff,lower_iff]
      unfold precedes
      rw [show (i+1≤tick P y x) = (i≤tick P y x) by apply propext;omega,
        show (tick P y x < i+1)=(tick P y x < i) by apply propext;omega]
    simp [lower_iff,hy]
  simp [step,place,he]

theorem displacement (hp : Regular P) (hx : x ∈ P) (hij : i ≤ j) :
    place P j x ≤ place P i x + (↑(j-i : ℕ) : ℤ) ∧
    place P i x ≤ place P j x + (↑(j-i : ℕ) : ℤ) := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have := move_step hp hx j
    unfold step at this
    omega

def speed (P : Finset ℂ) (i j : ℕ) (x : ℂ) :=
  (place P i x + (↑(j-i : ℕ) : ℤ) - place P j x).toNat

theorem speed_eq (hp : Regular P) (hx : x ∈ P) (hij : i ≤ j) :
    (speed P i j x : ℤ) = place P i x + ↑(j-i : ℕ) - place P j x := by
  have := displacement hp hx hij
  unfold speed
  omega

def zone (P : Finset ℂ) (i j H : ℕ) (x : ℂ) := speed P i j x / (H+1)

theorem zone_lt (hp : Regular P) (hx : x ∈ P) (hij : i ≤ j)
    (hh : j-i < q*(H+1)) : zone P i j H x < 2*q := by
  have h := displacement hp hx hij
  unfold zone speed
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < H+1)).mpr
  rw [Nat.mul_assoc]
  omega

theorem zone_step (h : zone P i j H x = zone P i j H y) :
    speed P i j x ≤ speed P i j y + H := by
  unfold zone at h
  have hs : speed P i j x < (speed P i j y / (H+1)+1)*(H+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < H+1)).mp (by omega)
  rw [add_mul,one_mul] at hs
  have := Nat.div_mul_le_self (speed P i j y) (H+1)
  omega

def Apart (P : Finset ℂ) (i j H : ℕ) (x y : ℂ) :=
  place P i x + (H:ℤ) < place P i y ∧ place P j y + (H:ℤ) < place P j x

theorem near_left (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (he : Apart P i j H x y) (hxz : meeting P i j x z)
    (hs : zone P i j H z = zone P i j H x) : meeting P i j z y := by
  have hij := hxz.2.1.trans hxz.2.2.le
  obtain ⟨hl,hr⟩ := (meeting_iff hp hx hz hij).mp hxz
  have h₀ := speed_eq hp hx hij
  have h₁ := speed_eq hp hz hij
  have h₂ := zone_step hs
  obtain ⟨hu,hv⟩ := he
  exact (meeting_iff hp hz hy hij).mpr (by omega)

theorem near_right (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (he : Apart P i j H x y) (hzy : meeting P i j z y)
    (hs : zone P i j H z = zone P i j H y) : meeting P i j x z := by
  have hij := hzy.2.1.trans hzy.2.2.le
  obtain ⟨hl,hr⟩ := (meeting_iff hp hz hy hij).mp hzy
  have h₀ := speed_eq hp hy hij
  have h₁ := speed_eq hp hz hij
  have h₂ := zone_step hs.symm
  obtain ⟨hu,hv⟩ := he
  exact (meeting_iff hp hx hz hij).mpr (by omega)

def snug (P : Finset ℂ) (i j H : ℕ) :=
  (active P i j).filter fun e => ¬Apart P i j H e.1 e.2

theorem snug_size (hp : Regular P) (hij : i ≤ j) (H : ℕ) :
    (snug P i j H).card ≤ P.card*(2*H) := by
  let F (e : ℂ × ℂ) := if place P i e.2 ≤ place P i e.1 + (H:ℤ)
    then (e.1,true,(place P i e.2 - place P i e.1 - 1).toNat)
    else (e.1,false,(place P j e.1 - place P j e.2 - 1).toNat)
  let B := P ×ˢ ((univ : Finset Bool) ×ˢ range H)
  have hn (e) (he : e ∈ snug P i j H) :
      e.1 ∈ P ∧ e.2 ∈ P ∧ place P i e.1 < place P i e.2 ∧ place P j e.2 < place P j e.1 := by
    obtain ⟨h₀,h₁,h⟩ := mem_active.mp (mem_filter.mp he).1
    exact ⟨h₀,h₁,(meeting_iff hp h₀ h₁ hij).mp h⟩
  have hm : Set.MapsTo F ↑(snug P i j H) ↑B := by
    intro e he
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hn _ he
    have hne := (mem_filter.mp he).2
    unfold Apart at hne
    unfold F
    split <;> exact mem_product.mpr ⟨h₀,mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp;omega)⟩⟩
  have hi : Set.InjOn F ↑(snug P i j H) := by
    intro e he f hf hh
    obtain ⟨_,he₁,he₂,he₃⟩ := hn _ he
    obtain ⟨_,hf₁,hf₂,hf₃⟩ := hn _ hf
    unfold F at hh
    split at hh <;> split at hh <;> simp only [Prod.mk.injEq,Bool.true_eq_false,
      Bool.false_eq_true,and_false,false_and] at hh
    · obtain ⟨h₀,_,h₁⟩ := hh
      refine Prod.ext h₀ (hp.place_inj i he₁ hf₁ ?_)
      rw [h₀] at h₁ he₂
      omega
    obtain ⟨h₀,_,h₁⟩ := hh
    refine Prod.ext h₀ (hp.place_inj j he₁ hf₁ ?_)
    rw [h₀] at h₁ he₃
    omega
  exact (card_le_card_of_injOn F hm hi).trans_eq (by simp [B])


end Directions.Wiring.Sectors
