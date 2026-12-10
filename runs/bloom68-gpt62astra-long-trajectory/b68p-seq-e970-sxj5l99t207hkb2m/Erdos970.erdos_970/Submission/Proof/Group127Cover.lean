import Submission.Proof.Group127Keys

/-! # Outer counting cover and the common modulus (8)

The cover uses the *lower endpoints* of moving dyads in the length test.
Hence the price of the integer-box volume cancels before summing over
fixed defects. In particular neither `#P` nor the number of owners occurs. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Real
noncomputable section
variable (F : Family)

def boxes := (F.Q.image base) ×ˢ (Fintype.piFinset fun _ : Fin F.r => F.S.image base)
def poles := F.P ∩ Ioc 0 F.cap
def length (B : Box F.r) (t : ℕ) := min F.cap ⌊F.X*F.W / ((B.vol:ℝ)*t)⌋₊
def pairs (B : Box F.r) (t : ℕ) := (Ioc 0 (length F B t)).sigma Nat.divisors
def cover (H : ℕ) : Finset (Key F.r) := (boxes F).sigma fun B =>
  ((Ioc 0 F.cap) ×ˢ modes H) ×ˢ (poles F).sigma (pairs F B)

theorem box_spec {B : Box F.r} (h : B ∈ boxes F) : 0<B.1 ∧ (∀ i, 0<B.2 i) ∧ 0<B.vol := by
  obtain ⟨hq,hs⟩ := mem_product.mp h
  have pp {U : Finset ℕ} {x : ℕ} (hx : x ∈ U.image base) : 0<x := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx; exact base_pos _
  have hs' := fun i => pp (Fintype.mem_piFinset.mp hs i)
  exact ⟨pp hq,hs',Nat.mul_pos (pp hq) (prod_pos fun i _ => hs' i)⟩

theorem key_box {H : ℕ} {x : Atom} (hx : x ∈ atoms F H) : (key F x).1 ∈ boxes F := by
  have ha := ((mem_atoms F).mp hx).2.1
  exact mem_product.mpr ⟨mem_image_of_mem _ (mem_names.mp ha).1,Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (row_mem F ha i)⟩

theorem key_width {H : ℕ} {x : Atom} (hx : x ∈ atoms F H) :
    let g := key F x; (g.f:ℝ)*g.1.vol*g.t ≤ F.X*F.W := by
  have ha := ((mem_atoms F).mp hx).2.1
  have le : ∏ i, base (row F x.a i) ≤ F.slotProd x.a := by
    rw [← row_prod F ha]; apply prod_le_prod'; intro i _
    exact (in_prime_dyad (F.banks.slotPrime _ (row_mem F ha i)).ne_zero).1
  dsimp only [key,Key.f,Key.t,Box.vol,Nat.cast_mul]
  have h := F.name_length ha
  calc _ = (F.rest x.a:ℝ) * (∏ i, base (row F x.a i) : ℕ) * x.a.2.1 * base x.a.1 := by push_cast; ring
       _ ≤ (F.rest x.a:ℝ)*F.slotProd x.a*x.a.2.1*base x.a.1 := by gcongr
       _ ≤ _ := h

theorem groups_sub (H : ℕ) : groups F H ⊆ cover F H := by
  intro g hg; obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  obtain ⟨hd,ha,he,_,hh⟩ := (mem_atoms F).mp hx
  have dvd : F.rest x.a ∣ column x.a := F.factor ha ▸ dvd_mul_right ..
  have dvd' : x.a.2.1 ∣ column x.a := (dvd_mul_right x.a.2.1 x.a.2.2).trans (dvd_mul_left ..)
  have cb := F.le_cap (F.name_mem ha); have cp := (F.name_sf ha).ne_zero.bot_lt
  have hf : F.rest x.a ≤ F.cap := (Nat.le_of_dvd cp dvd).trans cb
  have ht := F.banks.pole_pos (mem_names.mp ha).2.1
  have inp : x.a.2.1 ∈ poles F := mem_inter.mpr ⟨(mem_names.mp ha).2.1,mem_Ioc.mpr ⟨ht,(Nat.le_of_dvd cp dvd').trans cb⟩⟩
  have fl := key_width F hx
  have bv := (box_spec F (key_box F hx)).2.2
  have hf' : F.rest x.a ≤ length F (key F x).1 x.a.2.1 := by
    apply le_min hf; apply Nat.le_floor; rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr bv) (Nat.cast_pos.mpr ht)),← mul_assoc]; exact fl
  exact mem_sigma.mpr ⟨key_box F hx,mem_product.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨(F.div_spec hd).1,(F.div_spec hd).2.1⟩,hh⟩,
    mem_sigma.mpr ⟨inp,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨(F.factor_spec ha).2.1.ne_zero.bot_lt,hf'⟩,he⟩⟩⟩⟩

theorem length_price {B : Box F.r} (hb : B ∈ boxes F) {t : ℕ} (ht : t ∈ poles F) :
    (length F B t:ℝ)*B.vol*t ≤ F.X*F.W := by
  have tp := (mem_Ioc.mp (mem_inter.mp ht).2).1
  have vp := (box_spec F hb).2.2
  have wp := F.hW; have xp := F.X_nonneg
  rw [mul_assoc,← le_div_iff₀ (mul_pos (Nat.cast_pos.mpr vp) (Nat.cast_pos.mpr tp))]
  exact (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (by positivity))

/-- Common conductor bound, including a compulsory defect. A large `t` does
not cost a factor `t` since the surviving cofactor prefix shortens by `1/t`. -/
theorem modulus_price {H : ℕ} {g : Key F.r} (hg : g ∈ groups F H) : 0<g.m ∧
    (g.m:ℝ)*g.1.vol ≤ 2*F.X^2*F.W^2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg; let g := key F x
  obtain ⟨hd,ha,he,_,_⟩ := (mem_atoms F).mp hx
  have hdp := (F.div_spec hd).1; have hep := Nat.pos_of_mem_divisors he; have htp := F.banks.pole_pos (mem_names.mp ha).2.1
  refine ⟨Nat.mul_pos htp (Nat.lcm_pos hdp hep),?_⟩
  have le : Nat.lcm x.d x.e ≤ x.d*F.rest x.a := (Nat.lcm_le_mul hdp hep).trans (Nat.mul_le_mul_left x.d (Nat.le_of_dvd (F.factor_spec ha).2.1.ne_zero.bot_lt (Nat.dvd_of_mem_divisors he)))
  have dc := (Nat.cast_le.mpr (F.div_spec hd).2.1 : (x.d:ℝ)≤F.cap).trans F.cap_le
  have ww := key_width F hx
  change ((x.a.2.1 * Nat.lcm x.d x.e : ℕ):ℝ)*g.1.vol ≤ _
  push_cast
  calc _ ≤ (x.a.2.1:ℝ)*(x.d*F.rest x.a:ℕ)*g.1.vol := by gcongr
       _ = (x.d:ℝ)*(g.f*g.1.vol*(g.t:ℝ)) := by dsimp [g,key,Key.f,Key.t]; push_cast; ring
       _ ≤ (2*F.X*F.W)*(F.X*F.W) := mul_le_mul dc ww (by positivity) (dc.trans' (Nat.cast_nonneg _))
       _ = _ := by ring

end
end Erdos970.Research.Group127
