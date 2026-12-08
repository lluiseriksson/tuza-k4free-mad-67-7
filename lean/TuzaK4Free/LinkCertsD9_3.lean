import TuzaK4Free.CertCore
set_option maxRecDepth 4096
namespace TuzaK4Free.LinkCerts

def certsD9_3 : List Cert9 := [
]
theorem d9_certs_verified_3 : checkAllD9 3 (genD9CfgsFor 3) certsD9_3 = true := by decide

end TuzaK4Free.LinkCerts
