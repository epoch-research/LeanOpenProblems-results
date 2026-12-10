import Submission.CertDataExtra

/-! # Direct, integer-only numerical validation of the dyadic root isolator -/
namespace E97Arith
open E97Cert

/-- An integer sum amenable to computation by reduction, with no quotients or subtypes. -/
def su (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => su f n + f n

theorem su_eq_sum {n : ℕ} (f : Nat → Int) : su f n = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp [su]
  | succ n ih => rw [su, Fin.sum_univ_castSucc, ih]; rfl

/-- Scaled central values of the two linear forms. These are themselves verified below. -/
def AH (i : Nat) : Int := (((0xffff0d44002b33613befb81d7fff86c65e1c505b7c872752bfffc36f48d09b957c3ee741dfffe4b1d03bc6ae49166bfb0ffff261793cc498d7e0cd1427fff9e8e68229287f73aeddfbfffcf57498972f559ac2da85fffea636891a468be8414f58ffff53b1fe3ed8acae01ade27fffb43bc7963bf017362b3abfffda30910321cab7b3ede51fffef8d53742f3ed2527fb5effff7cb89945c2078f566d5d7fffc7a234696a8f7833ba42bfffe3d515ea6b915c2d40415ffff40cc801bef2447ea508affffa0f9b0fb743291771fec7fffd868fffc8e67f9a50118bfffec37bbb877d44a81831cdffff7f123914e58e7c50b16effffbf9a9bbad08c937b40197fffe6670d10bb1cf2634910bffff33b6ead0e8b732a265c9ffffb14f0f151f3e665e9654ffffd8be59776facb7ee27207ffff17db184e9103954c75bbffff8c4b6c5aac01ee560625ffffd7a1efe3549b2c11e0c4ffffebd440b5e313e267fef17ffff9833f5d2084a56ee0933ffffcc58c1d8af5ac9c8efddfffff15360deb01226c48a16fffff8bf6dfdfe70ad417aa87ffffe5e845cb8d7dc297901bfffff313871516e88d2376c9fffffe5f83df2d967a04b5f8ffffff30680f8f9dc12f71d87ffffffffef1ace22190874937b6a018e25356b2fcccaf979bd95ec23a43e9848081b64c6debb361c9aec7b07a0947834ef55a14e43a637f4dd56d0eeb7a6c777ff70026b460f13495bd1594732df6f816b24b969dde7a4a6cfec33e8ed930a610ef34d07bd4806dd071a1404ab796342c94da0381f36e4f9e1bc8fb8b8e8b5c9dd479730fade36c725a18a82e3cdbb40e0ef12ca160abec4f7756d3a9e778511a68cc3728333c8ef9e9bc05c3808a02c2c6f4288811ddf16905d743e427359e594deeefefe6e97d31ac7c154b7f37739261489e9e737400862dbbb795355b934f30c4cf491cf : Nat) >>> (i*97) &&& 158456325028528675187087900671 : Nat) : Int) - 0
def AL (i : Nat) : Int := (((0x9552a5b66f7e85285a5fcecb955268b4ea9dbb02022aea8595524016e50d32bc44caa225953dbe1061a7c287dcd17281953d44d58910909f67999959952853e5468050a6b6812477952817abf2c9e8e4997e2f9595132147d2e58fecb36a88f995128b6706236b66607f31c394fd354f26f6f5d4a9a0ef4594fce5fd1738df05f69564c594e74a42b818d036e0359cbb94e6f163703775d6e57f29cb94d0fdff005fc5ba537d918394d0ea63b239e63df3dae50194bb0b630959a2cae73c6edf94ba4617797d2c10c701fcd594a41247a8e0d809a382bf9394a3ff4a05ebf598823498cf948d5b9e06c7de21d75a778f948d3f24064ae9966a85bb7794768644f0e0692c57e8335b94764c7d0eeb612e995fd2f5945f77c3489d5c3caf148ff3945f48357058ee3c7962b59594485318c0bee22ea26976db94481a22c2a322c0ab17b9219430f5f99757117afed0a74f9430ec6c5f33cde9b725bedf9419b10051ccd9d8e525b41794197803724f0e7c0300397b940259dcb6397e7f5e355e1d9401f0b4534648170809836593eac3b9eed473c383939a5993ea8ad2ce320f756abdea3193d3249df9990cc3a33065c593d31b35d3c1bb55e190826993bbb9ed06f83208b792fa370241e377a672b5233b32437902222a30878daa07218c03d502020cb731954901768ee9d001e18fa95df44813d48b120b01c0b80dccfd5338b5284c89019f8aeed6f0bc1c9cf33932017e0e37163d781c4d8ae008015c473c8ed881aefeb8231b013a3c0838661238a8c313210117f2692b30305a6f87ce5d00f5710a3094ce95c1a4e71a00d2be6b3aa9e58fb9b5b1a400afe11cf25089df3d21ce17008cdff44691bab4a3ffc13e0069c1ec76478d467895a35600468deec61f71680bfcfabb00234aefde185b919cad76ea000000000000000000000000 : Nat) >>> (i*96) &&& 79228162514264337593543950335 : Nat) : Int) - 45721064273264966941325353793

/-- Skip multiplying by an identically zero Jacobian entry. -/
def prod (i k j : Nat) : Int := if IJz k j = 0 then 0 else Uz i k * IJz k j
@[simp] theorem prod_eq (i k j : Nat) : prod i k j = Uz i k * IJz k j := by
  rw [prod]; split <;> simp_all

/-- Per-row dyadic interval verification. The approximate inverse is scaled by `2^120`,
whereas each central coordinate is scaled by `2^96` and `IF` is scaled by `2^192`. -/
def good (i : Nat) : Prop :=
  su (fun j => |Hz i j|) 56 ≤ 6 ∧
  su (fun j => |Lz i j|) 56 ≤ 6 ∧
  su (fun j => |Uz i j|) 56 ≤ 2^157 ∧
  AH i = su (fun k => Hz i k * Cz k) 56 ∧
  AL i = su (fun k => Lz i k * Cz k) 56 ∧
  IFz i = (AH i)^2+3*(AL i)^2 - 4*(2^192) ∧
  (∀ j : Fin 56, IJz i j = 2*AH i*Hz i j+6*AL i*Lz i j) ∧
  su (fun j => |(if i = j then (2:ℤ)^216 else 0) - su (fun k => prod i k j) 56|) 56 ≤ 2^214 ∧
  |su (fun k => Uz i k * IFz k) 56| ≤ 2^241
instance decGood (i : Nat) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked_0 : good 0 := by decide +kernel
theorem checked_1 : good 1 := by decide +kernel
theorem checked_2 : good 2 := by decide +kernel
theorem checked_3 : good 3 := by decide +kernel
theorem checked_4 : good 4 := by decide +kernel
theorem checked_5 : good 5 := by decide +kernel
theorem checked_6 : good 6 := by decide +kernel
theorem checked_7 : good 7 := by decide +kernel
theorem checked_8 : good 8 := by decide +kernel
theorem checked_9 : good 9 := by decide +kernel
theorem checked_10 : good 10 := by decide +kernel
theorem checked_11 : good 11 := by decide +kernel
theorem checked_12 : good 12 := by decide +kernel
theorem checked_13 : good 13 := by decide +kernel
theorem checked_14 : good 14 := by decide +kernel
theorem checked_15 : good 15 := by decide +kernel
theorem checked_16 : good 16 := by decide +kernel
theorem checked_17 : good 17 := by decide +kernel
theorem checked_18 : good 18 := by decide +kernel
theorem checked_19 : good 19 := by decide +kernel
theorem checked_20 : good 20 := by decide +kernel
theorem checked_21 : good 21 := by decide +kernel
theorem checked_22 : good 22 := by decide +kernel
theorem checked_23 : good 23 := by decide +kernel
theorem checked_24 : good 24 := by decide +kernel
theorem checked_25 : good 25 := by decide +kernel
theorem checked_26 : good 26 := by decide +kernel
theorem checked_27 : good 27 := by decide +kernel
theorem checked_28 : good 28 := by decide +kernel
theorem checked_29 : good 29 := by decide +kernel
theorem checked_30 : good 30 := by decide +kernel
theorem checked_31 : good 31 := by decide +kernel
theorem checked_32 : good 32 := by decide +kernel
theorem checked_33 : good 33 := by decide +kernel
theorem checked_34 : good 34 := by decide +kernel
theorem checked_35 : good 35 := by decide +kernel
theorem checked_36 : good 36 := by decide +kernel
theorem checked_37 : good 37 := by decide +kernel
theorem checked_38 : good 38 := by decide +kernel
theorem checked_39 : good 39 := by decide +kernel
theorem checked_40 : good 40 := by decide +kernel
theorem checked_41 : good 41 := by decide +kernel
theorem checked_42 : good 42 := by decide +kernel
theorem checked_43 : good 43 := by decide +kernel
theorem checked_44 : good 44 := by decide +kernel
theorem checked_45 : good 45 := by decide +kernel
theorem checked_46 : good 46 := by decide +kernel
theorem checked_47 : good 47 := by decide +kernel
theorem checked_48 : good 48 := by decide +kernel
theorem checked_49 : good 49 := by decide +kernel
theorem checked_50 : good 50 := by decide +kernel
theorem checked_51 : good 51 := by decide +kernel
theorem checked_52 : good 52 := by decide +kernel
theorem checked_53 : good 53 := by decide +kernel
theorem checked_54 : good 54 := by decide +kernel
theorem checked_55 : good 55 := by decide +kernel

theorem checked_all (i : Fin 56) : good i := by
  fin_cases i
  exact checked_0
  exact checked_1
  exact checked_2
  exact checked_3
  exact checked_4
  exact checked_5
  exact checked_6
  exact checked_7
  exact checked_8
  exact checked_9
  exact checked_10
  exact checked_11
  exact checked_12
  exact checked_13
  exact checked_14
  exact checked_15
  exact checked_16
  exact checked_17
  exact checked_18
  exact checked_19
  exact checked_20
  exact checked_21
  exact checked_22
  exact checked_23
  exact checked_24
  exact checked_25
  exact checked_26
  exact checked_27
  exact checked_28
  exact checked_29
  exact checked_30
  exact checked_31
  exact checked_32
  exact checked_33
  exact checked_34
  exact checked_35
  exact checked_36
  exact checked_37
  exact checked_38
  exact checked_39
  exact checked_40
  exact checked_41
  exact checked_42
  exact checked_43
  exact checked_44
  exact checked_45
  exact checked_46
  exact checked_47
  exact checked_48
  exact checked_49
  exact checked_50
  exact checked_51
  exact checked_52
  exact checked_53
  exact checked_54
  exact checked_55
end E97Arith
