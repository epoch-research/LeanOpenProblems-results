import Submission.RawMask
import Submission.SeamCell

/-! Physical masked digits have radices `p,R,p,R`, in increasing order of significance. -/
noncomputable section
namespace Erdos66.GuardedCell
open Finset

/-- The four limbs of one physical digit. -/
@[ext] structure Dig (p R : ℕ) where
  x : ZMod p
  hx : Fin R
  y : ZMod p
  hy : Fin R

abbrev Bit := Fin 2

def join (n a b : ℕ) := a + n*b
@[simp] lemma join_mod {n a : ℕ} (ha : a < n) (b : ℕ) : join n a b % n = a := by
  simp [join, Nat.mod_eq_of_lt ha]
@[simp] lemma join_div {n a : ℕ} (ha : a < n) (b : ℕ) : join n a b / n = b := by
  simp [join, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha]
lemma join_lt {n a b m : ℕ} (ha : a < n) (hb : b < m) : join n a b < n*m := by
  unfold join
  calc
    _ < n + n*b := Nat.add_lt_add_right ha _
    _ = n*(b+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb
lemma join_eq_iff {n a b u v : ℕ} (ha : a<n) (hb : b<n) :
    join n a u = join n b v ↔ a=b ∧ u=v := by
  constructor
  · intro h; exact ⟨by simpa [ha,hb] using congrArg (· % n) h,
      by simpa [ha,hb] using congrArg (· / n) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

variable {p K L R EB : ℕ} {ED : ℝ} [Fact p.Prime]

def Dig.pack (d : Dig p R) : ℕ := join p d.x.val (join R d.hx.val (join p d.y.val d.hy.val))

def unpack (p R : ℕ) (hR : 0<R) (d : ℕ) : Dig p R :=
  ⟨d, ⟨d/p % R, Nat.mod_lt _ hR⟩, (d/p/R : ℕ), ⟨d/p/R/p % R, Nat.mod_lt _ hR⟩⟩

lemma Dig.pack_lt (d : Dig p R) : d.pack < (p*R)^2 := by
  rw [show (p*R)^2 = p*(R*(p*R)) by ring]
  exact join_lt (ZMod.val_lt _) (join_lt d.hx.isLt (join_lt (ZMod.val_lt _) d.hy.isLt))

lemma unpack_pack (hR : 0<R) (d : Dig p R) : unpack p R hR d.pack = d := by
  have hcast (z w : ℕ) : ((join p z w : ℕ) : ZMod p) = z := by simp [join]
  ext <;> simp [unpack, Dig.pack, ZMod.val_lt, hcast, d.hx.isLt, Nat.mod_eq_of_lt d.hy.isLt]

lemma pack_unpack (hR : 0<R) {t : ℕ} (ht : t < (p*R)^2) : (unpack p R hR t).pack = t := by
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  have htop : t / p / R / p < R := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hR, Nat.div_lt_iff_lt_mul hp]
    convert ht using 1; ring
  simp only [Dig.pack, unpack, join, ZMod.val_natCast, Nat.mod_eq_of_lt htop, Nat.mod_add_div]

/-- The partner repeat and carry are determined by the target repeat, first repeat and raw carry. -/
def bump {n : ℕ} (H a : Fin n) (k : Bit) : Bit := if H.val < a.val+k.val then 1 else 0

def mate {n : ℕ} (H a : Fin n) (k : Bit) : Fin n :=
  if h : H.val < a.val+k.val then ⟨H.val+n-(a.val+k.val), by omega⟩
  else ⟨H.val-(a.val+k.val), by omega⟩

lemma mate_eq {n : ℕ} (H a : Fin n) (k : Bit) :
    a.val+(mate H a k).val+k.val = H.val+n*(bump H a k).val := by
  unfold mate bump
  split <;> simp_all <;> omega

lemma mate_unique {n : ℕ} {H a b : Fin n} {k q : Bit}
    (h : a.val+b.val+k.val = H.val+n*q.val) :
    b = mate H a k ∧ q = bump H a k := by
  have hq : q = bump H a k := by
    apply Fin.ext
    by_cases ht : H.val < a.val+k.val
    · simp only [bump, if_pos ht, Fin.val_one]
      by_contra hn
      have e : q.val = 0 := by omega
      rw [e, Nat.mul_zero, Nat.add_zero] at h; omega
    · simp only [bump, if_neg ht, Fin.val_zero]
      by_contra hn
      have e : q.val = 1 := by omega
      rw [e, Nat.mul_one] at h; omega
  refine ⟨Fin.ext ?_, hq⟩
  rw [hq, ← mate_eq] at h
  omega

lemma bump_fixed {n : ℕ} {H a : Fin n} (ha : a ≠ H) (k k' : Bit) : bump H a k = bump H a k' := by
  have : a.val ≠ H.val := fun h => ha (Fin.ext h)
  unfold bump; split <;> split <;> first | rfl | omega

/-- Carry out of a single position, including its incoming bit. -/
def bitQuot {n a b : ℕ} (ha : a<n) (hb : b<n) (c : Bit) : Bit :=
  ⟨(a+b+c.val)/n, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt ha)).2 (by omega)⟩

lemma split_join {n a b H u v U : ℕ} (ha : a<n) (hb : b<n) (hH : H<n) (c : Bit)
    (h : join n a u + join n b v + c.val = join n H U) :
    a+b+c.val = H+n*(bitQuot ha hb c).val ∧ u+v+(bitQuot ha hb c).val = U := by
  have hn := Nat.zero_lt_of_lt ha
  have de := Nat.mod_add_div (a+b+c.val) n
  have h' : join n ((a+b+c.val)%n) (u+v+(a+b+c.val)/n) = join n H U := by
    calc _ = ((a+b+c.val)%n+n*((a+b+c.val)/n)) + n*u + n*v := by unfold join; ring
         _ = _ := by rw [de]; convert h using 1; unfold join; ring
  obtain ⟨h₁,h₂⟩ := (join_eq_iff (Nat.mod_lt _ hn) hH).1 h'
  exact ⟨by simpa [← h₁, bitQuot] using de.symm,h₂⟩

/-- A carry certificate for the four separate limbs. In particular `g` is the carry
out of the first repeat, not the carry out of the first field digit. -/
structure Link (T a b : Dig p R) (c : Bit) where
  k : Bit
  g : Bit
  l : Bit
  o : Bit
  ex : a.x.val+b.x.val+c.val = T.x.val+p*k.val
  eh : a.hx.val+b.hx.val+k.val = T.hx.val+R*g.val
  ey : a.y.val+b.y.val+g.val = T.y.val+p*l.val
  ev : a.hy.val+b.hy.val+l.val = T.hy.val+R*o.val

omit [Fact p.Prime] in
lemma Link.total {T a b : Dig p R} {c : Bit} (w : Link T a b c) :
    a.pack+b.pack+c.val = T.pack+(p*R)^2*w.o.val := by
  unfold Dig.pack join
  linear_combination w.ex + p*w.eh + (p*R)*w.ey + (p*R*p)*w.ev

lemma link_exists {T a b : Dig p R} {c : Bit}
    (h : (a.pack+b.pack+c.val) % (p*R)^2 = T.pack) : Nonempty (Link T a b c) := by
  let o := bitQuot a.pack_lt b.pack_lt c
  have htot : a.pack+b.pack+c.val = T.pack+(p*R)^2*o.val := by
    simpa [←h, o, bitQuot] using (Nat.mod_add_div (a.pack+b.pack+c.val) ((p*R)^2)).symm
  have htot' : a.pack+b.pack+c.val = join p T.x.val (join R T.hx.val
      (join p T.y.val (join R T.hy.val o.val))) := by
    rw [htot]; unfold Dig.pack join; ring
  obtain ⟨ex, e₁⟩ := split_join (ZMod.val_lt a.x) (ZMod.val_lt b.x) (ZMod.val_lt T.x) c htot'
  obtain ⟨eh, e₂⟩ := split_join a.hx.isLt b.hx.isLt T.hx.isLt _ e₁
  obtain ⟨ey, ev⟩ := split_join (ZMod.val_lt a.y) (ZMod.val_lt b.y) (ZMod.val_lt T.y) _ e₂
  exact ⟨⟨_,_,_,o,ex,eh,ey,ev⟩⟩

/-- A family of independent field seeds and positive tag and repeat radices. -/
structure Family where
  p : ℕ → ℕ
  K : ℕ → ℕ
  L : ℕ → ℕ
  R : ℕ → ℕ
  EB : ℕ → ℕ
  ED : ℕ → ℝ
  prime : ∀ f, Fact (p f).Prime
  hK : ∀ f, 0<K f
  hR : ∀ f, 0<R f
  seed : ∀ f, @RawMask.Seed (p f) (K f) (L f) (EB f) (prime f) (ED f)

attribute [instance] Family.prime

variable (S : RawMask.Seed p K L EB ED)

def ordinate (i : Fin K) (x : ZMod p) := x^2 / (↑(S.off+i.val) : ZMod p)
def mask (i : Fin K) (a : Dig p R) : Prop := a.y = ordinate S i a.x
def keyCode (hx hy col : ℕ) := Nat.pair hx (Nat.pair hy col)
def digitCode (i : Fin K) (a : Dig p R) := keyCode a.hx a.hy (S.col i a.x)

lemma keyCode_eq {u v s u' v' s' : ℕ} : keyCode u v s = keyCode u' v' s' ↔
    u=u' ∧ v=v' ∧ s=s' := by simp [keyCode, Nat.pair_eq_pair]

def tag (F : Family) (f i : ℕ) : Fin (F.K f) := ⟨i % F.K f, Nat.mod_lt _ (F.hK f)⟩
@[simp] lemma tag_val (F : Family) (f : ℕ) (i : Fin (F.K f)) : tag F f i.val = i := by
  ext; exact Nat.mod_eq_of_lt i.isLt

/-- The concrete repeated-digit layout with the externally supplied stage windows. -/
def layout (F : Family) (lo hi stage : ℕ → ℕ) : Geom.Layout where
  M f := (F.p f * F.R f)^2
  K := F.K
  hM f := pow_pos (Nat.mul_pos (F.prime f).out.pos (F.hR f)) _
  hK := F.hK
  lo := lo
  hi := hi
  stage := stage
  allowed f i d := mask (F.seed f) (tag F f i) (unpack _ _ (F.hR f) d)
  code f i d := digitCode (F.seed f) (tag F f i) (unpack _ _ (F.hR f) d)

end Erdos66.GuardedCell
