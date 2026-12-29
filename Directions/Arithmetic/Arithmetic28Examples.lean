module

public import Directions.Arithmetic.Arithmetic28Lattice

/-!
# Integer examples indexed by the number of points modulo six

Complete hexagons save six directions. Deleting one vertex saves four.
For even orders use antipodal pairs, otherwise use a geometric segment.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise

namespace Directions.Arithmetic

open Phase Turn.Shapes Turn.Petals
variable {k h i j n r : ℕ} {S : Finset ℂ}

/-- The saving from 2n, attained by integer points on an ellipse. -/
def saving (n : ℕ) : ℕ :=
  if 6∣n then 6 else if 2∣n ∨ 6∣(n+1) then 4 else 3

def minimum (n : ℕ) := 2*n-saving n

def SampleSet (P : Finset ℂ) (n : ℕ) : Prop :=
  IntegerPoints P ∧ General P ∧ OnEllipse P ∧ (∀ x∈P, Vertex P x) ∧ P.card=n

namespace Hex

theorem size (k : ℕ) (hh : 0<h) : (layers step h k).card=k*h :=
  layers_size hh (unit_ne step_unit) (distinct hh k) le_rfl

theorem products_sub (hh : 0<h) (hk : 0<k) (hs : S⊆layers step h k) :
    products S ⊆ layers step h (2*k-1) := by
  have hu : UnitSet S := fun x hx => layers_unit hh step_unit _ (hs hx)
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
  rw [←layers_mul hh hk]
  exact mul_mem_mul (hs hx) (hs hy)

theorem endpoint_missing (hh : 0<h) (hd : h∣2) (hk : 2≤k) (hl : i=0 ∨ i=2*k-2) :
    step^i ∉ products (layers step h k) := by
  intro hz
  obtain ⟨x,hx,y,hy,hne,he⟩ := (mem_products (layers_unit hh step_unit)).mp hz
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_layers.mp hx
  obtain ⟨b,hb,v,hv,rfl⟩ := mem_layers.mp hy
  rw [mul_mul_mul_comm,←pow_add] at he
  obtain ⟨hi,heq⟩ := coord_inj (unit_ne step_unit) (distinct hh (2*k)) hh
    (by omega : a+b<2*k) (by omega : i<2*k)
    (mul_mem_roots hh hu hv) (one_mem_roots hh) (by rwa [mul_one])
  have hu' : u*u=1 := by
    obtain ⟨r,hr⟩ := hd
    rw [←sq,hr,pow_mul,(mem_roots hh).mp hu,one_pow]
  have h1 := mul_left_cancel₀ (unit_ne (roots_unit hh hu)) (hu'.trans heq.symm)
  exact hne (by rw [h1,show a=b by omega])

theorem short_count (hh : 0<h) (hd : h∣2) (hk : 2≤k) :
    (lines (layers step h k)).card + 2 ≤ (2*k-1)*h := by
  let U := layers step h (2*k-1)
  have ht : step^(2*k-2) ∈ U :=
    mem_layers.mpr ⟨_,by omega,1,one_mem_roots hh,mul_one _⟩
  have h1 : step^0 ∈ U :=
    mem_layers.mpr ⟨_,by omega,1,one_mem_roots hh,mul_one _⟩
  have hx : step^(2*k-2) ∈ U.erase (step^0) :=
    mem_erase.mpr ⟨by rw [pow_zero];exact step_order (by omega), ht⟩
  have hs : products (layers step h k) ⊆ (U.erase (step^0)).erase (step^(2*k-2)) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,products_sub hh (by omega) (Subset.refl _) hz⟩⟩
    · exact fun e => endpoint_missing hh hd hk (.inr rfl) (e ▸ hz)
    exact fun e => endpoint_missing hh hd hk (.inl rfl) (e ▸ hz)
  have hle := card_le_card hs
  rw [prod_card,←card_lines,card_erase_of_mem hx,card_erase_of_mem h1] at hle
  have hu : U.card=(2*k-1)*h := size _ hh
  have hm : 2 ≤ (2*k-1)*h := by
    exact (show 2=2*1 by decide).le.trans (Nat.mul_le_mul (by omega) hh)
  omega

theorem make (hh : 0<h) (hd : h∣6) (hs : S⊆layers step h k) :
    SampleSet (S.image (clear k)) S.card := by
  have he := ellipse hh hs
  exact ⟨integer hh hd hs,he.general,he,convex he,card_image_of_injective _ (clear k).injective⟩

theorem hexagons (hk : 0<k) (hr : n = 6*k ∨ n+1=6*k) :
    ∃ P, SampleSet P n ∧ (lines P).card ≤ 12*k-6 := by
  have ht := size k (by decide : 0<6)
  obtain ⟨S,hs,hn⟩ := exists_subset_card_eq (show n ≤ (layers step 6 k).card by omega)
  refine ⟨_,hn ▸ make (by decide : 0<6) (dvd_refl _) hs,?_⟩
  rw [card_lines_affine,card_lines,←prod_card]
  exact (card_le_card (products_sub (by decide) hk hs)).trans
    ((size _ (by decide)).le.trans (by omega))

theorem short (hh : 0<h) (hd : h∣2) (hk : 2≤k) :
    ∃ P, SampleSet P (k*h) ∧ (lines P).card+2 ≤ (2*k-1)*h := by
  have ht := make (k:=k) hh (dvd_trans hd (by decide)) (Subset.refl _)
  rw [size k hh] at ht
  exact ⟨_,ht,by rw [card_lines_affine];exact short_count hh hd hk⟩

theorem examples (hn : 3≤n) : ∃ P, SampleSet P n ∧ (lines P).card ≤ minimum n := by
  unfold minimum saving
  split
  next h =>
    obtain ⟨k,hk⟩ := h
    obtain ⟨P,hp,hm⟩ := hexagons (by omega : 0<k) (Or.inl hk)
    exact ⟨P,hp,by omega⟩
  split
  next h =>
    rcases h with ⟨k,hk⟩|⟨k,hk⟩
    · obtain ⟨P,hp,hm⟩ := short (by decide : 0<2) (dvd_refl _) (by omega : 2≤k)
      rw [show k*2=n by omega] at hp
      exact ⟨P,hp,by omega⟩
    obtain ⟨P,hp,hm⟩ := hexagons (by omega : 0<k) (Or.inr hk)
    exact ⟨P,hp,by omega⟩
  obtain ⟨P,hp,hm⟩ := short (by decide : 0<1) (by decide) (by omega : 2≤n)
  rw [mul_one] at hp
  exact ⟨P,hp,by omega⟩

end Hex

theorem six_sharp (hk : 0<k) :
    ∃ P, SampleSet P (6*k) ∧ (lines P).card+6=2*P.card := by
  obtain ⟨P,hp,hm⟩ := Hex.hexagons hk (Or.inl (rfl : 6*k=6*k))
  have ht := (rational_conic hp.1.over hp.2.1 hp.2.2.1.onConic).lower
  have hn := hp.2.2.2.2
  exact ⟨P,hp,by omega⟩

end Directions.Arithmetic
