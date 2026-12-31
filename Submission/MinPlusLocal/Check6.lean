import Submission.MinPlusLocal.Regions
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096
namespace MinPlus38.Cert

theorem reg6_ok : reg6.pass = true := by decide +kernel
#print axioms reg6_ok
end MinPlus38.Cert
