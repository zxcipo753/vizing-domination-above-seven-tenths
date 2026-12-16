module

public import Vizing73.CertShards.Shard01
public import Vizing73.CertShards.Shard02
public import Vizing73.CertShards.Shard03
public import Vizing73.CertShards.Shard04
public import Vizing73.CertShards.Shard05
public import Vizing73.CertShards.Shard06
public import Vizing73.CertShards.Shard07
public import Vizing73.CertShards.Shard08
public import Vizing73.CertShards.Shard09
public import Vizing73.CertShards.Shard10
public import Vizing73.CertShards.Shard11
public import Vizing73.CertShards.Shard12
public import Vizing73.CertShards.Shard13
public import Vizing73.CertShards.Shard14
public import Vizing73.CertShards.Shard15
public import Vizing73.CertShards.Shard16
public import Vizing73.CertShards.Shard17
public import Vizing73.CertShards.Shard18
public import Vizing73.CertShards.Shard19
public import Vizing73.CertShards.Shard20

@[expose] public section

namespace Vizing73.Cert

def node04_0002 : Tree := .fork row0001 row0002
theorem node04_0002_ok : replay ⟨0,46875,0,46875⟩ node04_0002 = true :=
  replay_fork (b := ⟨0,46875,0,46875⟩) row0001_ok row0002_ok

def node06_0005 : Tree := .fork row0004 row0005
theorem node06_0005_ok : replay ⟨46875,70312,46875,70312⟩ node06_0005 = true :=
  replay_fork (b := ⟨46875,70312,46875,70312⟩) row0004_ok row0005_ok

def node08_0009 : Tree := .fork row0008 row0009
theorem node08_0009_ok : replay ⟨82031,93750,70312,93750⟩ node08_0009 = true :=
  replay_fork (b := ⟨82031,93750,70312,93750⟩) row0008_ok row0009_ok

def node07_0009 : Tree := .fork row0007 node08_0009
theorem node07_0009_ok : replay ⟨70312,93750,70312,93750⟩ node07_0009 = true :=
  replay_fork (b := ⟨70312,93750,70312,93750⟩) row0007_ok node08_0009_ok

def node06_0009 : Tree := .fork row0006 node07_0009
theorem node06_0009_ok : replay ⟨70312,93750,46875,93750⟩ node06_0009 = true :=
  replay_fork (b := ⟨70312,93750,46875,93750⟩) row0006_ok node07_0009_ok

def node05_0009 : Tree := .fork node06_0005 node06_0009
theorem node05_0009_ok : replay ⟨46875,93750,46875,93750⟩ node05_0009 = true :=
  replay_fork (b := ⟨46875,93750,46875,93750⟩) node06_0005_ok node06_0009_ok

def node04_0009 : Tree := .fork row0003 node05_0009
theorem node04_0009_ok : replay ⟨46875,93750,0,93750⟩ node04_0009 = true :=
  replay_fork (b := ⟨46875,93750,0,93750⟩) row0003_ok node05_0009_ok

def node03_0009 : Tree := .fork node04_0002 node04_0009
theorem node03_0009_ok : replay ⟨0,93750,0,93750⟩ node03_0009 = true :=
  replay_fork (b := ⟨0,93750,0,93750⟩) node04_0002_ok node04_0009_ok

def node04_0011 : Tree := .fork row0010 row0011
theorem node04_0011_ok : replay ⟨93750,187500,0,93750⟩ node04_0011 = true :=
  replay_fork (b := ⟨93750,187500,0,93750⟩) row0010_ok row0011_ok

def node08_0014 : Tree := .fork row0013 row0014
theorem node08_0014_ok : replay ⟨99609,105468,93750,105468⟩ node08_0014 = true :=
  replay_fork (b := ⟨99609,105468,93750,105468⟩) row0013_ok row0014_ok

def node07_0014 : Tree := .fork row0012 node08_0014
theorem node07_0014_ok : replay ⟨93750,105468,93750,105468⟩ node07_0014 = true :=
  replay_fork (b := ⟨93750,105468,93750,105468⟩) row0012_ok node08_0014_ok

def node11_0020 : Tree := .fork row0019 row0020
theorem node11_0020_ok : replay ⟨114257,117187,111327,117187⟩ node11_0020 = true :=
  replay_fork (b := ⟨114257,117187,111327,117187⟩) row0019_ok row0020_ok

def node10_0020 : Tree := .fork row0018 node11_0020
theorem node10_0020_ok : replay ⟨111327,117187,111327,117187⟩ node10_0020 = true :=
  replay_fork (b := ⟨111327,117187,111327,117187⟩) row0018_ok node11_0020_ok

def node09_0020 : Tree := .fork row0017 node10_0020
theorem node09_0020_ok : replay ⟨111327,117187,105468,117187⟩ node09_0020 = true :=
  replay_fork (b := ⟨111327,117187,105468,117187⟩) row0017_ok node10_0020_ok

def node08_0020 : Tree := .fork row0016 node09_0020
theorem node08_0020_ok : replay ⟨105468,117187,105468,117187⟩ node08_0020 = true :=
  replay_fork (b := ⟨105468,117187,105468,117187⟩) row0016_ok node09_0020_ok

def node07_0020 : Tree := .fork row0015 node08_0020
theorem node07_0020_ok : replay ⟨105468,117187,93750,117187⟩ node07_0020 = true :=
  replay_fork (b := ⟨105468,117187,93750,117187⟩) row0015_ok node08_0020_ok

def node06_0020 : Tree := .fork node07_0014 node07_0020
theorem node06_0020_ok : replay ⟨93750,117187,93750,117187⟩ node06_0020 = true :=
  replay_fork (b := ⟨93750,117187,93750,117187⟩) node07_0014_ok node07_0020_ok

def node11_0024 : Tree := .fork row0023 row0024
theorem node11_0024_ok : replay ⟨117187,123046,111327,117187⟩ node11_0024 = true :=
  replay_fork (b := ⟨117187,123046,111327,117187⟩) row0023_ok row0024_ok

def node10_0024 : Tree := .fork row0022 node11_0024
theorem node10_0024_ok : replay ⟨117187,123046,105468,117187⟩ node10_0024 = true :=
  replay_fork (b := ⟨117187,123046,105468,117187⟩) row0022_ok node11_0024_ok

def node10_0026 : Tree := .fork row0025 row0026
theorem node10_0026_ok : replay ⟨123046,128906,105468,117187⟩ node10_0026 = true :=
  replay_fork (b := ⟨123046,128906,105468,117187⟩) row0025_ok row0026_ok

def node09_0026 : Tree := .fork node10_0024 node10_0026
theorem node09_0026_ok : replay ⟨117187,128906,105468,117187⟩ node09_0026 = true :=
  replay_fork (b := ⟨117187,128906,105468,117187⟩) node10_0024_ok node10_0026_ok

def node08_0026 : Tree := .fork row0021 node09_0026
theorem node08_0026_ok : replay ⟨117187,128906,93750,117187⟩ node08_0026 = true :=
  replay_fork (b := ⟨117187,128906,93750,117187⟩) row0021_ok node09_0026_ok

def node09_0029 : Tree := .fork row0028 row0029
theorem node09_0029_ok : replay ⟨128906,140625,105468,117187⟩ node09_0029 = true :=
  replay_fork (b := ⟨128906,140625,105468,117187⟩) row0028_ok row0029_ok

def node08_0029 : Tree := .fork row0027 node09_0029
theorem node08_0029_ok : replay ⟨128906,140625,93750,117187⟩ node08_0029 = true :=
  replay_fork (b := ⟨128906,140625,93750,117187⟩) row0027_ok node09_0029_ok

def node07_0029 : Tree := .fork node08_0026 node08_0029
theorem node07_0029_ok : replay ⟨117187,140625,93750,117187⟩ node07_0029 = true :=
  replay_fork (b := ⟨117187,140625,93750,117187⟩) node08_0026_ok node08_0029_ok

def node10_0032 : Tree := .fork row0031 row0032
theorem node10_0032_ok : replay ⟨120116,123046,117187,123046⟩ node10_0032 = true :=
  replay_fork (b := ⟨120116,123046,117187,123046⟩) row0031_ok row0032_ok

def node09_0032 : Tree := .fork row0030 node10_0032
theorem node09_0032_ok : replay ⟨117187,123046,117187,123046⟩ node09_0032 = true :=
  replay_fork (b := ⟨117187,123046,117187,123046⟩) row0030_ok node10_0032_ok

def node11_0034 : Tree := .fork row0033 row0034
theorem node11_0034_ok : replay ⟨123046,125976,117187,123046⟩ node11_0034 = true :=
  replay_fork (b := ⟨123046,125976,117187,123046⟩) row0033_ok row0034_ok

def node11_0036 : Tree := .fork row0035 row0036
theorem node11_0036_ok : replay ⟨125976,128906,117187,123046⟩ node11_0036 = true :=
  replay_fork (b := ⟨125976,128906,117187,123046⟩) row0035_ok row0036_ok

def node10_0036 : Tree := .fork node11_0034 node11_0036
theorem node10_0036_ok : replay ⟨123046,128906,117187,123046⟩ node10_0036 = true :=
  replay_fork (b := ⟨123046,128906,117187,123046⟩) node11_0034_ok node11_0036_ok

def node11_0039 : Tree := .fork row0038 row0039
theorem node11_0039_ok : replay ⟨125976,128906,123046,128906⟩ node11_0039 = true :=
  replay_fork (b := ⟨125976,128906,123046,128906⟩) row0038_ok row0039_ok

def node10_0039 : Tree := .fork row0037 node11_0039
theorem node10_0039_ok : replay ⟨123046,128906,123046,128906⟩ node10_0039 = true :=
  replay_fork (b := ⟨123046,128906,123046,128906⟩) row0037_ok node11_0039_ok

def node09_0039 : Tree := .fork node10_0036 node10_0039
theorem node09_0039_ok : replay ⟨123046,128906,117187,128906⟩ node09_0039 = true :=
  replay_fork (b := ⟨123046,128906,117187,128906⟩) node10_0036_ok node10_0039_ok

def node08_0039 : Tree := .fork node09_0032 node09_0039
theorem node08_0039_ok : replay ⟨117187,128906,117187,128906⟩ node08_0039 = true :=
  replay_fork (b := ⟨117187,128906,117187,128906⟩) node09_0032_ok node09_0039_ok

def node12_0041 : Tree := .fork row0040 row0041
theorem node12_0041_ok : replay ⟨128906,131835,117187,123046⟩ node12_0041 = true :=
  replay_fork (b := ⟨128906,131835,117187,123046⟩) row0040_ok row0041_ok

def node12_0043 : Tree := .fork row0042 row0043
theorem node12_0043_ok : replay ⟨131835,134765,117187,123046⟩ node12_0043 = true :=
  replay_fork (b := ⟨131835,134765,117187,123046⟩) row0042_ok row0043_ok

def node11_0043 : Tree := .fork node12_0041 node12_0043
theorem node11_0043_ok : replay ⟨128906,134765,117187,123046⟩ node11_0043 = true :=
  replay_fork (b := ⟨128906,134765,117187,123046⟩) node12_0041_ok node12_0043_ok

def node11_0045 : Tree := .fork row0044 row0045
theorem node11_0045_ok : replay ⟨128906,134765,123046,128906⟩ node11_0045 = true :=
  replay_fork (b := ⟨128906,134765,123046,128906⟩) row0044_ok row0045_ok

def node10_0045 : Tree := .fork node11_0043 node11_0045
theorem node10_0045_ok : replay ⟨128906,134765,117187,128906⟩ node10_0045 = true :=
  replay_fork (b := ⟨128906,134765,117187,128906⟩) node11_0043_ok node11_0045_ok

def node12_0047 : Tree := .fork row0046 row0047
theorem node12_0047_ok : replay ⟨134765,137695,117187,123046⟩ node12_0047 = true :=
  replay_fork (b := ⟨134765,137695,117187,123046⟩) row0046_ok row0047_ok

def node11_0048 : Tree := .fork node12_0047 row0048
theorem node11_0048_ok : replay ⟨134765,140625,117187,123046⟩ node11_0048 = true :=
  replay_fork (b := ⟨134765,140625,117187,123046⟩) node12_0047_ok row0048_ok

def node12_0050 : Tree := .fork row0049 row0050
theorem node12_0050_ok : replay ⟨134765,137695,123046,128906⟩ node12_0050 = true :=
  replay_fork (b := ⟨134765,137695,123046,128906⟩) row0049_ok row0050_ok

def node12_0052 : Tree := .fork row0051 row0052
theorem node12_0052_ok : replay ⟨137695,140625,123046,128906⟩ node12_0052 = true :=
  replay_fork (b := ⟨137695,140625,123046,128906⟩) row0051_ok row0052_ok

def node11_0052 : Tree := .fork node12_0050 node12_0052
theorem node11_0052_ok : replay ⟨134765,140625,123046,128906⟩ node11_0052 = true :=
  replay_fork (b := ⟨134765,140625,123046,128906⟩) node12_0050_ok node12_0052_ok

def node10_0052 : Tree := .fork node11_0048 node11_0052
theorem node10_0052_ok : replay ⟨134765,140625,117187,128906⟩ node10_0052 = true :=
  replay_fork (b := ⟨134765,140625,117187,128906⟩) node11_0048_ok node11_0052_ok

def node09_0052 : Tree := .fork node10_0045 node10_0052
theorem node09_0052_ok : replay ⟨128906,140625,117187,128906⟩ node09_0052 = true :=
  replay_fork (b := ⟨128906,140625,117187,128906⟩) node10_0045_ok node10_0052_ok

def node11_0055 : Tree := .fork row0054 row0055
theorem node11_0055_ok : replay ⟨131835,134765,128906,134765⟩ node11_0055 = true :=
  replay_fork (b := ⟨131835,134765,128906,134765⟩) row0054_ok row0055_ok

def node10_0055 : Tree := .fork row0053 node11_0055
theorem node10_0055_ok : replay ⟨128906,134765,128906,134765⟩ node10_0055 = true :=
  replay_fork (b := ⟨128906,134765,128906,134765⟩) row0053_ok node11_0055_ok

def node12_0057 : Tree := .fork row0056 row0057
theorem node12_0057_ok : replay ⟨134765,137695,128906,134765⟩ node12_0057 = true :=
  replay_fork (b := ⟨134765,137695,128906,134765⟩) row0056_ok row0057_ok

def node12_0059 : Tree := .fork row0058 row0059
theorem node12_0059_ok : replay ⟨137695,140625,128906,134765⟩ node12_0059 = true :=
  replay_fork (b := ⟨137695,140625,128906,134765⟩) row0058_ok row0059_ok

def node11_0059 : Tree := .fork node12_0057 node12_0059
theorem node11_0059_ok : replay ⟨134765,140625,128906,134765⟩ node11_0059 = true :=
  replay_fork (b := ⟨134765,140625,128906,134765⟩) node12_0057_ok node12_0059_ok

def node12_0062 : Tree := .fork row0061 row0062
theorem node12_0062_ok : replay ⟨137695,140625,134765,140625⟩ node12_0062 = true :=
  replay_fork (b := ⟨137695,140625,134765,140625⟩) row0061_ok row0062_ok

def node11_0062 : Tree := .fork row0060 node12_0062
theorem node11_0062_ok : replay ⟨134765,140625,134765,140625⟩ node11_0062 = true :=
  replay_fork (b := ⟨134765,140625,134765,140625⟩) row0060_ok node12_0062_ok

def node10_0062 : Tree := .fork node11_0059 node11_0062
theorem node10_0062_ok : replay ⟨134765,140625,128906,140625⟩ node10_0062 = true :=
  replay_fork (b := ⟨134765,140625,128906,140625⟩) node11_0059_ok node11_0062_ok

def node09_0062 : Tree := .fork node10_0055 node10_0062
theorem node09_0062_ok : replay ⟨128906,140625,128906,140625⟩ node09_0062 = true :=
  replay_fork (b := ⟨128906,140625,128906,140625⟩) node10_0055_ok node10_0062_ok

def node08_0062 : Tree := .fork node09_0052 node09_0062
theorem node08_0062_ok : replay ⟨128906,140625,117187,140625⟩ node08_0062 = true :=
  replay_fork (b := ⟨128906,140625,117187,140625⟩) node09_0052_ok node09_0062_ok

def node07_0062 : Tree := .fork node08_0039 node08_0062
theorem node07_0062_ok : replay ⟨117187,140625,117187,140625⟩ node07_0062 = true :=
  replay_fork (b := ⟨117187,140625,117187,140625⟩) node08_0039_ok node08_0062_ok

def node06_0062 : Tree := .fork node07_0029 node07_0062
theorem node06_0062_ok : replay ⟨117187,140625,93750,140625⟩ node06_0062 = true :=
  replay_fork (b := ⟨117187,140625,93750,140625⟩) node07_0029_ok node07_0062_ok

def node05_0062 : Tree := .fork node06_0020 node06_0062
theorem node05_0062_ok : replay ⟨93750,140625,93750,140625⟩ node05_0062 = true :=
  replay_fork (b := ⟨93750,140625,93750,140625⟩) node06_0020_ok node06_0062_ok

def node11_0066 : Tree := .fork row0065 row0066
theorem node11_0066_ok : replay ⟨140625,152343,123046,128906⟩ node11_0066 = true :=
  replay_fork (b := ⟨140625,152343,123046,128906⟩) row0065_ok row0066_ok

def node10_0066 : Tree := .fork row0064 node11_0066
theorem node10_0066_ok : replay ⟨140625,152343,117187,128906⟩ node10_0066 = true :=
  replay_fork (b := ⟨140625,152343,117187,128906⟩) row0064_ok node11_0066_ok

def node09_0067 : Tree := .fork node10_0066 row0067
theorem node09_0067_ok : replay ⟨140625,164062,117187,128906⟩ node09_0067 = true :=
  replay_fork (b := ⟨140625,164062,117187,128906⟩) node10_0066_ok row0067_ok

def node11_0069 : Tree := .fork row0068 row0069
theorem node11_0069_ok : replay ⟨140625,152343,128906,134765⟩ node11_0069 = true :=
  replay_fork (b := ⟨140625,152343,128906,134765⟩) row0068_ok row0069_ok

def node11_0071 : Tree := .fork row0070 row0071
theorem node11_0071_ok : replay ⟨140625,152343,134765,140625⟩ node11_0071 = true :=
  replay_fork (b := ⟨140625,152343,134765,140625⟩) row0070_ok row0071_ok

def node10_0071 : Tree := .fork node11_0069 node11_0071
theorem node10_0071_ok : replay ⟨140625,152343,128906,140625⟩ node10_0071 = true :=
  replay_fork (b := ⟨140625,152343,128906,140625⟩) node11_0069_ok node11_0071_ok

def node11_0073 : Tree := .fork row0072 row0073
theorem node11_0073_ok : replay ⟨152343,158202,128906,140625⟩ node11_0073 = true :=
  replay_fork (b := ⟨152343,158202,128906,140625⟩) row0072_ok row0073_ok

def node11_0075 : Tree := .fork row0074 row0075
theorem node11_0075_ok : replay ⟨158202,164062,128906,140625⟩ node11_0075 = true :=
  replay_fork (b := ⟨158202,164062,128906,140625⟩) row0074_ok row0075_ok

def node10_0075 : Tree := .fork node11_0073 node11_0075
theorem node10_0075_ok : replay ⟨152343,164062,128906,140625⟩ node10_0075 = true :=
  replay_fork (b := ⟨152343,164062,128906,140625⟩) node11_0073_ok node11_0075_ok

def node09_0075 : Tree := .fork node10_0071 node10_0075
theorem node09_0075_ok : replay ⟨140625,164062,128906,140625⟩ node09_0075 = true :=
  replay_fork (b := ⟨140625,164062,128906,140625⟩) node10_0071_ok node10_0075_ok

def node08_0075 : Tree := .fork node09_0067 node09_0075
theorem node08_0075_ok : replay ⟨140625,164062,117187,140625⟩ node08_0075 = true :=
  replay_fork (b := ⟨140625,164062,117187,140625⟩) node09_0067_ok node09_0075_ok

def node07_0075 : Tree := .fork row0063 node08_0075
theorem node07_0075_ok : replay ⟨140625,164062,93750,140625⟩ node07_0075 = true :=
  replay_fork (b := ⟨140625,164062,93750,140625⟩) row0063_ok node08_0075_ok

def node08_0078 : Tree := .fork row0077 row0078
theorem node08_0078_ok : replay ⟨164062,187500,117187,140625⟩ node08_0078 = true :=
  replay_fork (b := ⟨164062,187500,117187,140625⟩) row0077_ok row0078_ok

def node07_0078 : Tree := .fork row0076 node08_0078
theorem node07_0078_ok : replay ⟨164062,187500,93750,140625⟩ node07_0078 = true :=
  replay_fork (b := ⟨164062,187500,93750,140625⟩) row0076_ok node08_0078_ok

def node06_0078 : Tree := .fork node07_0075 node07_0078
theorem node06_0078_ok : replay ⟨140625,187500,93750,140625⟩ node06_0078 = true :=
  replay_fork (b := ⟨140625,187500,93750,140625⟩) node07_0075_ok node07_0078_ok

def node10_0081 : Tree := .fork row0080 row0081
theorem node10_0081_ok : replay ⟨143554,146484,140625,146484⟩ node10_0081 = true :=
  replay_fork (b := ⟨143554,146484,140625,146484⟩) row0080_ok row0081_ok

def node09_0081 : Tree := .fork row0079 node10_0081
theorem node09_0081_ok : replay ⟨140625,146484,140625,146484⟩ node09_0081 = true :=
  replay_fork (b := ⟨140625,146484,140625,146484⟩) row0079_ok node10_0081_ok

def node09_0083 : Tree := .fork row0082 row0083
theorem node09_0083_ok : replay ⟨146484,152343,140625,152343⟩ node09_0083 = true :=
  replay_fork (b := ⟨146484,152343,140625,152343⟩) row0082_ok row0083_ok

def node08_0083 : Tree := .fork node09_0081 node09_0083
theorem node08_0083_ok : replay ⟨140625,152343,140625,152343⟩ node08_0083 = true :=
  replay_fork (b := ⟨140625,152343,140625,152343⟩) node09_0081_ok node09_0083_ok

def node10_0085 : Tree := .fork row0084 row0085
theorem node10_0085_ok : replay ⟨152343,158202,140625,152343⟩ node10_0085 = true :=
  replay_fork (b := ⟨152343,158202,140625,152343⟩) row0084_ok row0085_ok

def node10_0087 : Tree := .fork row0086 row0087
theorem node10_0087_ok : replay ⟨158202,164062,140625,152343⟩ node10_0087 = true :=
  replay_fork (b := ⟨158202,164062,140625,152343⟩) row0086_ok row0087_ok

def node09_0087 : Tree := .fork node10_0085 node10_0087
theorem node09_0087_ok : replay ⟨152343,164062,140625,152343⟩ node09_0087 = true :=
  replay_fork (b := ⟨152343,164062,140625,152343⟩) node10_0085_ok node10_0087_ok

def node10_0090 : Tree := .fork row0089 row0090
theorem node10_0090_ok : replay ⟨158202,164062,152343,164062⟩ node10_0090 = true :=
  replay_fork (b := ⟨158202,164062,152343,164062⟩) row0089_ok row0090_ok

def node09_0090 : Tree := .fork row0088 node10_0090
theorem node09_0090_ok : replay ⟨152343,164062,152343,164062⟩ node09_0090 = true :=
  replay_fork (b := ⟨152343,164062,152343,164062⟩) row0088_ok node10_0090_ok

def node08_0090 : Tree := .fork node09_0087 node09_0090
theorem node08_0090_ok : replay ⟨152343,164062,140625,164062⟩ node08_0090 = true :=
  replay_fork (b := ⟨152343,164062,140625,164062⟩) node09_0087_ok node09_0090_ok

def node07_0090 : Tree := .fork node08_0083 node08_0090
theorem node07_0090_ok : replay ⟨140625,164062,140625,164062⟩ node07_0090 = true :=
  replay_fork (b := ⟨140625,164062,140625,164062⟩) node08_0083_ok node08_0090_ok

def node11_0092 : Tree := .fork row0091 row0092
theorem node11_0092_ok : replay ⟨164062,169921,140625,152343⟩ node11_0092 = true :=
  replay_fork (b := ⟨164062,169921,140625,152343⟩) row0091_ok row0092_ok

def node11_0094 : Tree := .fork row0093 row0094
theorem node11_0094_ok : replay ⟨169921,175781,140625,152343⟩ node11_0094 = true :=
  replay_fork (b := ⟨169921,175781,140625,152343⟩) row0093_ok row0094_ok

def node10_0094 : Tree := .fork node11_0092 node11_0094
theorem node10_0094_ok : replay ⟨164062,175781,140625,152343⟩ node10_0094 = true :=
  replay_fork (b := ⟨164062,175781,140625,152343⟩) node11_0092_ok node11_0094_ok

def node11_0096 : Tree := .fork row0095 row0096
theorem node11_0096_ok : replay ⟨164062,169921,152343,164062⟩ node11_0096 = true :=
  replay_fork (b := ⟨164062,169921,152343,164062⟩) row0095_ok row0096_ok

def node11_0098 : Tree := .fork row0097 row0098
theorem node11_0098_ok : replay ⟨169921,175781,152343,164062⟩ node11_0098 = true :=
  replay_fork (b := ⟨169921,175781,152343,164062⟩) row0097_ok row0098_ok

def node10_0098 : Tree := .fork node11_0096 node11_0098
theorem node10_0098_ok : replay ⟨164062,175781,152343,164062⟩ node10_0098 = true :=
  replay_fork (b := ⟨164062,175781,152343,164062⟩) node11_0096_ok node11_0098_ok

def node09_0098 : Tree := .fork node10_0094 node10_0098
theorem node09_0098_ok : replay ⟨164062,175781,140625,164062⟩ node09_0098 = true :=
  replay_fork (b := ⟨164062,175781,140625,164062⟩) node10_0094_ok node10_0098_ok

def node11_0100 : Tree := .fork row0099 row0100
theorem node11_0100_ok : replay ⟨175781,181640,140625,152343⟩ node11_0100 = true :=
  replay_fork (b := ⟨175781,181640,140625,152343⟩) row0099_ok row0100_ok

def node10_0101 : Tree := .fork node11_0100 row0101
theorem node10_0101_ok : replay ⟨175781,187500,140625,152343⟩ node10_0101 = true :=
  replay_fork (b := ⟨175781,187500,140625,152343⟩) node11_0100_ok row0101_ok

def node11_0103 : Tree := .fork row0102 row0103
theorem node11_0103_ok : replay ⟨175781,181640,152343,164062⟩ node11_0103 = true :=
  replay_fork (b := ⟨175781,181640,152343,164062⟩) row0102_ok row0103_ok

def node11_0105 : Tree := .fork row0104 row0105
theorem node11_0105_ok : replay ⟨181640,187500,152343,164062⟩ node11_0105 = true :=
  replay_fork (b := ⟨181640,187500,152343,164062⟩) row0104_ok row0105_ok

def node10_0105 : Tree := .fork node11_0103 node11_0105
theorem node10_0105_ok : replay ⟨175781,187500,152343,164062⟩ node10_0105 = true :=
  replay_fork (b := ⟨175781,187500,152343,164062⟩) node11_0103_ok node11_0105_ok

def node09_0105 : Tree := .fork node10_0101 node10_0105
theorem node09_0105_ok : replay ⟨175781,187500,140625,164062⟩ node09_0105 = true :=
  replay_fork (b := ⟨175781,187500,140625,164062⟩) node10_0101_ok node10_0105_ok

def node08_0105 : Tree := .fork node09_0098 node09_0105
theorem node08_0105_ok : replay ⟨164062,187500,140625,164062⟩ node08_0105 = true :=
  replay_fork (b := ⟨164062,187500,140625,164062⟩) node09_0098_ok node09_0105_ok

def node10_0108 : Tree := .fork row0107 row0108
theorem node10_0108_ok : replay ⟨169921,175781,164062,175781⟩ node10_0108 = true :=
  replay_fork (b := ⟨169921,175781,164062,175781⟩) row0107_ok row0108_ok

def node09_0108 : Tree := .fork row0106 node10_0108
theorem node09_0108_ok : replay ⟨164062,175781,164062,175781⟩ node09_0108 = true :=
  replay_fork (b := ⟨164062,175781,164062,175781⟩) row0106_ok node10_0108_ok

def node11_0110 : Tree := .fork row0109 row0110
theorem node11_0110_ok : replay ⟨175781,181640,164062,175781⟩ node11_0110 = true :=
  replay_fork (b := ⟨175781,181640,164062,175781⟩) row0109_ok row0110_ok

def node11_0112 : Tree := .fork row0111 row0112
theorem node11_0112_ok : replay ⟨181640,187500,164062,175781⟩ node11_0112 = true :=
  replay_fork (b := ⟨181640,187500,164062,175781⟩) row0111_ok row0112_ok

def node10_0112 : Tree := .fork node11_0110 node11_0112
theorem node10_0112_ok : replay ⟨175781,187500,164062,175781⟩ node10_0112 = true :=
  replay_fork (b := ⟨175781,187500,164062,175781⟩) node11_0110_ok node11_0112_ok

def node11_0115 : Tree := .fork row0114 row0115
theorem node11_0115_ok : replay ⟨181640,187500,175781,187500⟩ node11_0115 = true :=
  replay_fork (b := ⟨181640,187500,175781,187500⟩) row0114_ok row0115_ok

def node10_0115 : Tree := .fork row0113 node11_0115
theorem node10_0115_ok : replay ⟨175781,187500,175781,187500⟩ node10_0115 = true :=
  replay_fork (b := ⟨175781,187500,175781,187500⟩) row0113_ok node11_0115_ok

def node09_0115 : Tree := .fork node10_0112 node10_0115
theorem node09_0115_ok : replay ⟨175781,187500,164062,187500⟩ node09_0115 = true :=
  replay_fork (b := ⟨175781,187500,164062,187500⟩) node10_0112_ok node10_0115_ok

def node08_0115 : Tree := .fork node09_0108 node09_0115
theorem node08_0115_ok : replay ⟨164062,187500,164062,187500⟩ node08_0115 = true :=
  replay_fork (b := ⟨164062,187500,164062,187500⟩) node09_0108_ok node09_0115_ok

def node07_0115 : Tree := .fork node08_0105 node08_0115
theorem node07_0115_ok : replay ⟨164062,187500,140625,187500⟩ node07_0115 = true :=
  replay_fork (b := ⟨164062,187500,140625,187500⟩) node08_0105_ok node08_0115_ok

def node06_0115 : Tree := .fork node07_0090 node07_0115
theorem node06_0115_ok : replay ⟨140625,187500,140625,187500⟩ node06_0115 = true :=
  replay_fork (b := ⟨140625,187500,140625,187500⟩) node07_0090_ok node07_0115_ok

def node05_0115 : Tree := .fork node06_0078 node06_0115
theorem node05_0115_ok : replay ⟨140625,187500,93750,187500⟩ node05_0115 = true :=
  replay_fork (b := ⟨140625,187500,93750,187500⟩) node06_0078_ok node06_0115_ok

def node04_0115 : Tree := .fork node05_0062 node05_0115
theorem node04_0115_ok : replay ⟨93750,187500,93750,187500⟩ node04_0115 = true :=
  replay_fork (b := ⟨93750,187500,93750,187500⟩) node05_0062_ok node05_0115_ok

def node03_0115 : Tree := .fork node04_0011 node04_0115
theorem node03_0115_ok : replay ⟨93750,187500,0,187500⟩ node03_0115 = true :=
  replay_fork (b := ⟨93750,187500,0,187500⟩) node04_0011_ok node04_0115_ok

def node02_0115 : Tree := .fork node03_0009 node03_0115
theorem node02_0115_ok : replay ⟨0,187500,0,187500⟩ node02_0115 = true :=
  replay_fork (b := ⟨0,187500,0,187500⟩) node03_0009_ok node03_0115_ok

def node12_0120 : Tree := .fork row0119 row0120
theorem node12_0120_ok : replay ⟨187500,199218,152343,158202⟩ node12_0120 = true :=
  replay_fork (b := ⟨187500,199218,152343,158202⟩) row0119_ok row0120_ok

def node12_0122 : Tree := .fork row0121 row0122
theorem node12_0122_ok : replay ⟨187500,199218,158202,164062⟩ node12_0122 = true :=
  replay_fork (b := ⟨187500,199218,158202,164062⟩) row0121_ok row0122_ok

def node11_0122 : Tree := .fork node12_0120 node12_0122
theorem node11_0122_ok : replay ⟨187500,199218,152343,164062⟩ node11_0122 = true :=
  replay_fork (b := ⟨187500,199218,152343,164062⟩) node12_0120_ok node12_0122_ok

def node10_0122 : Tree := .fork row0118 node11_0122
theorem node10_0122_ok : replay ⟨187500,199218,140625,164062⟩ node10_0122 = true :=
  replay_fork (b := ⟨187500,199218,140625,164062⟩) row0118_ok node11_0122_ok

def node09_0123 : Tree := .fork node10_0122 row0123
theorem node09_0123_ok : replay ⟨187500,210937,140625,164062⟩ node09_0123 = true :=
  replay_fork (b := ⟨187500,210937,140625,164062⟩) node10_0122_ok row0123_ok

def node12_0125 : Tree := .fork row0124 row0125
theorem node12_0125_ok : replay ⟨187500,199218,164062,169921⟩ node12_0125 = true :=
  replay_fork (b := ⟨187500,199218,164062,169921⟩) row0124_ok row0125_ok

def node12_0127 : Tree := .fork row0126 row0127
theorem node12_0127_ok : replay ⟨187500,199218,169921,175781⟩ node12_0127 = true :=
  replay_fork (b := ⟨187500,199218,169921,175781⟩) row0126_ok row0127_ok

def node11_0127 : Tree := .fork node12_0125 node12_0127
theorem node11_0127_ok : replay ⟨187500,199218,164062,175781⟩ node11_0127 = true :=
  replay_fork (b := ⟨187500,199218,164062,175781⟩) node12_0125_ok node12_0127_ok

def node12_0129 : Tree := .fork row0128 row0129
theorem node12_0129_ok : replay ⟨199218,205077,164062,175781⟩ node12_0129 = true :=
  replay_fork (b := ⟨199218,205077,164062,175781⟩) row0128_ok row0129_ok

def node13_0132 : Tree := .fork row0131 row0132
theorem node13_0132_ok : replay ⟨205077,210937,169921,175781⟩ node13_0132 = true :=
  replay_fork (b := ⟨205077,210937,169921,175781⟩) row0131_ok row0132_ok

def node12_0132 : Tree := .fork row0130 node13_0132
theorem node12_0132_ok : replay ⟨205077,210937,164062,175781⟩ node12_0132 = true :=
  replay_fork (b := ⟨205077,210937,164062,175781⟩) row0130_ok node13_0132_ok

def node11_0132 : Tree := .fork node12_0129 node12_0132
theorem node11_0132_ok : replay ⟨199218,210937,164062,175781⟩ node11_0132 = true :=
  replay_fork (b := ⟨199218,210937,164062,175781⟩) node12_0129_ok node12_0132_ok

def node10_0132 : Tree := .fork node11_0127 node11_0132
theorem node10_0132_ok : replay ⟨187500,210937,164062,175781⟩ node10_0132 = true :=
  replay_fork (b := ⟨187500,210937,164062,175781⟩) node11_0127_ok node11_0132_ok

def node12_0134 : Tree := .fork row0133 row0134
theorem node12_0134_ok : replay ⟨187500,199218,175781,181640⟩ node12_0134 = true :=
  replay_fork (b := ⟨187500,199218,175781,181640⟩) row0133_ok row0134_ok

def node12_0136 : Tree := .fork row0135 row0136
theorem node12_0136_ok : replay ⟨187500,199218,181640,187500⟩ node12_0136 = true :=
  replay_fork (b := ⟨187500,199218,181640,187500⟩) row0135_ok row0136_ok

def node11_0136 : Tree := .fork node12_0134 node12_0136
theorem node11_0136_ok : replay ⟨187500,199218,175781,187500⟩ node11_0136 = true :=
  replay_fork (b := ⟨187500,199218,175781,187500⟩) node12_0134_ok node12_0136_ok

def node12_0138 : Tree := .fork row0137 row0138
theorem node12_0138_ok : replay ⟨199218,205077,175781,187500⟩ node12_0138 = true :=
  replay_fork (b := ⟨199218,205077,175781,187500⟩) row0137_ok row0138_ok

def node13_0140 : Tree := .fork row0139 row0140
theorem node13_0140_ok : replay ⟨205077,210937,175781,181640⟩ node13_0140 = true :=
  replay_fork (b := ⟨205077,210937,175781,181640⟩) row0139_ok row0140_ok

def node12_0141 : Tree := .fork node13_0140 row0141
theorem node12_0141_ok : replay ⟨205077,210937,175781,187500⟩ node12_0141 = true :=
  replay_fork (b := ⟨205077,210937,175781,187500⟩) node13_0140_ok row0141_ok

def node11_0141 : Tree := .fork node12_0138 node12_0141
theorem node11_0141_ok : replay ⟨199218,210937,175781,187500⟩ node11_0141 = true :=
  replay_fork (b := ⟨199218,210937,175781,187500⟩) node12_0138_ok node12_0141_ok

def node10_0141 : Tree := .fork node11_0136 node11_0141
theorem node10_0141_ok : replay ⟨187500,210937,175781,187500⟩ node10_0141 = true :=
  replay_fork (b := ⟨187500,210937,175781,187500⟩) node11_0136_ok node11_0141_ok

def node09_0141 : Tree := .fork node10_0132 node10_0141
theorem node09_0141_ok : replay ⟨187500,210937,164062,187500⟩ node09_0141 = true :=
  replay_fork (b := ⟨187500,210937,164062,187500⟩) node10_0132_ok node10_0141_ok

def node08_0141 : Tree := .fork node09_0123 node09_0141
theorem node08_0141_ok : replay ⟨187500,210937,140625,187500⟩ node08_0141 = true :=
  replay_fork (b := ⟨187500,210937,140625,187500⟩) node09_0123_ok node09_0141_ok

def node14_0146 : Tree := .fork row0145 row0146
theorem node14_0146_ok : replay ⟨210937,216796,172851,175781⟩ node14_0146 = true :=
  replay_fork (b := ⟨210937,216796,172851,175781⟩) row0145_ok row0146_ok

def node13_0146 : Tree := .fork row0144 node14_0146
theorem node13_0146_ok : replay ⟨210937,216796,169921,175781⟩ node13_0146 = true :=
  replay_fork (b := ⟨210937,216796,169921,175781⟩) row0144_ok node14_0146_ok

def node12_0146 : Tree := .fork row0143 node13_0146
theorem node12_0146_ok : replay ⟨210937,216796,164062,175781⟩ node12_0146 = true :=
  replay_fork (b := ⟨210937,216796,164062,175781⟩) row0143_ok node13_0146_ok

def node11_0147 : Tree := .fork node12_0146 row0147
theorem node11_0147_ok : replay ⟨210937,222656,164062,175781⟩ node11_0147 = true :=
  replay_fork (b := ⟨210937,222656,164062,175781⟩) node12_0146_ok row0147_ok

def node13_0149 : Tree := .fork row0148 row0149
theorem node13_0149_ok : replay ⟨210937,216796,175781,181640⟩ node13_0149 = true :=
  replay_fork (b := ⟨210937,216796,175781,181640⟩) row0148_ok row0149_ok

def node14_0151 : Tree := .fork row0150 row0151
theorem node14_0151_ok : replay ⟨210937,216796,181640,184570⟩ node14_0151 = true :=
  replay_fork (b := ⟨210937,216796,181640,184570⟩) row0150_ok row0151_ok

def node14_0153 : Tree := .fork row0152 row0153
theorem node14_0153_ok : replay ⟨210937,216796,184570,187500⟩ node14_0153 = true :=
  replay_fork (b := ⟨210937,216796,184570,187500⟩) row0152_ok row0153_ok

def node13_0153 : Tree := .fork node14_0151 node14_0153
theorem node13_0153_ok : replay ⟨210937,216796,181640,187500⟩ node13_0153 = true :=
  replay_fork (b := ⟨210937,216796,181640,187500⟩) node14_0151_ok node14_0153_ok

def node12_0153 : Tree := .fork node13_0149 node13_0153
theorem node12_0153_ok : replay ⟨210937,216796,175781,187500⟩ node12_0153 = true :=
  replay_fork (b := ⟨210937,216796,175781,187500⟩) node13_0149_ok node13_0153_ok

def node13_0155 : Tree := .fork row0154 row0155
theorem node13_0155_ok : replay ⟨216796,222656,175781,181640⟩ node13_0155 = true :=
  replay_fork (b := ⟨216796,222656,175781,181640⟩) row0154_ok row0155_ok

def node13_0157 : Tree := .fork row0156 row0157
theorem node13_0157_ok : replay ⟨216796,222656,181640,187500⟩ node13_0157 = true :=
  replay_fork (b := ⟨216796,222656,181640,187500⟩) row0156_ok row0157_ok

def node12_0157 : Tree := .fork node13_0155 node13_0157
theorem node12_0157_ok : replay ⟨216796,222656,175781,187500⟩ node12_0157 = true :=
  replay_fork (b := ⟨216796,222656,175781,187500⟩) node13_0155_ok node13_0157_ok

def node11_0157 : Tree := .fork node12_0153 node12_0157
theorem node11_0157_ok : replay ⟨210937,222656,175781,187500⟩ node11_0157 = true :=
  replay_fork (b := ⟨210937,222656,175781,187500⟩) node12_0153_ok node12_0157_ok

def node10_0157 : Tree := .fork node11_0147 node11_0157
theorem node10_0157_ok : replay ⟨210937,222656,164062,187500⟩ node10_0157 = true :=
  replay_fork (b := ⟨210937,222656,164062,187500⟩) node11_0147_ok node11_0157_ok

def node14_0161 : Tree := .fork row0160 row0161
theorem node14_0161_ok : replay ⟨222656,228515,181640,184570⟩ node14_0161 = true :=
  replay_fork (b := ⟨222656,228515,181640,184570⟩) row0160_ok row0161_ok

def node14_0163 : Tree := .fork row0162 row0163
theorem node14_0163_ok : replay ⟨222656,228515,184570,187500⟩ node14_0163 = true :=
  replay_fork (b := ⟨222656,228515,184570,187500⟩) row0162_ok row0163_ok

def node13_0163 : Tree := .fork node14_0161 node14_0163
theorem node13_0163_ok : replay ⟨222656,228515,181640,187500⟩ node13_0163 = true :=
  replay_fork (b := ⟨222656,228515,181640,187500⟩) node14_0161_ok node14_0163_ok

def node12_0163 : Tree := .fork row0159 node13_0163
theorem node12_0163_ok : replay ⟨222656,228515,175781,187500⟩ node12_0163 = true :=
  replay_fork (b := ⟨222656,228515,175781,187500⟩) row0159_ok node13_0163_ok

def node11_0164 : Tree := .fork node12_0163 row0164
theorem node11_0164_ok : replay ⟨222656,234375,175781,187500⟩ node11_0164 = true :=
  replay_fork (b := ⟨222656,234375,175781,187500⟩) node12_0163_ok row0164_ok

def node10_0164 : Tree := .fork row0158 node11_0164
theorem node10_0164_ok : replay ⟨222656,234375,164062,187500⟩ node10_0164 = true :=
  replay_fork (b := ⟨222656,234375,164062,187500⟩) row0158_ok node11_0164_ok

def node09_0164 : Tree := .fork node10_0157 node10_0164
theorem node09_0164_ok : replay ⟨210937,234375,164062,187500⟩ node09_0164 = true :=
  replay_fork (b := ⟨210937,234375,164062,187500⟩) node10_0157_ok node10_0164_ok

def node08_0164 : Tree := .fork row0142 node09_0164
theorem node08_0164_ok : replay ⟨210937,234375,140625,187500⟩ node08_0164 = true :=
  replay_fork (b := ⟨210937,234375,140625,187500⟩) row0142_ok node09_0164_ok

def node07_0164 : Tree := .fork node08_0141 node08_0164
theorem node07_0164_ok : replay ⟨187500,234375,140625,187500⟩ node07_0164 = true :=
  replay_fork (b := ⟨187500,234375,140625,187500⟩) node08_0141_ok node08_0164_ok

def node06_0164 : Tree := .fork row0117 node07_0164
theorem node06_0164_ok : replay ⟨187500,234375,93750,187500⟩ node06_0164 = true :=
  replay_fork (b := ⟨187500,234375,93750,187500⟩) row0117_ok node07_0164_ok

def node05_0165 : Tree := .fork node06_0164 row0165
theorem node05_0165_ok : replay ⟨187500,281250,93750,187500⟩ node05_0165 = true :=
  replay_fork (b := ⟨187500,281250,93750,187500⟩) node06_0164_ok row0165_ok

def node04_0165 : Tree := .fork row0116 node05_0165
theorem node04_0165_ok : replay ⟨187500,281250,0,187500⟩ node04_0165 = true :=
  replay_fork (b := ⟨187500,281250,0,187500⟩) row0116_ok node05_0165_ok

def node03_0166 : Tree := .fork node04_0165 row0166
theorem node03_0166_ok : replay ⟨187500,375000,0,187500⟩ node03_0166 = true :=
  replay_fork (b := ⟨187500,375000,0,187500⟩) node04_0165_ok row0166_ok

def node08_0169 : Tree := .fork row0168 row0169
theorem node08_0169_ok : replay ⟨193359,199218,187500,199218⟩ node08_0169 = true :=
  replay_fork (b := ⟨193359,199218,187500,199218⟩) row0168_ok row0169_ok

def node07_0169 : Tree := .fork row0167 node08_0169
theorem node07_0169_ok : replay ⟨187500,199218,187500,199218⟩ node07_0169 = true :=
  replay_fork (b := ⟨187500,199218,187500,199218⟩) row0167_ok node08_0169_ok

def node09_0171 : Tree := .fork row0170 row0171
theorem node09_0171_ok : replay ⟨199218,205077,187500,199218⟩ node09_0171 = true :=
  replay_fork (b := ⟨199218,205077,187500,199218⟩) row0170_ok row0171_ok

def node09_0173 : Tree := .fork row0172 row0173
theorem node09_0173_ok : replay ⟨205077,210937,187500,199218⟩ node09_0173 = true :=
  replay_fork (b := ⟨205077,210937,187500,199218⟩) row0172_ok row0173_ok

def node08_0173 : Tree := .fork node09_0171 node09_0173
theorem node08_0173_ok : replay ⟨199218,210937,187500,199218⟩ node08_0173 = true :=
  replay_fork (b := ⟨199218,210937,187500,199218⟩) node09_0171_ok node09_0173_ok

def node09_0176 : Tree := .fork row0175 row0176
theorem node09_0176_ok : replay ⟨205077,210937,199218,210937⟩ node09_0176 = true :=
  replay_fork (b := ⟨205077,210937,199218,210937⟩) row0175_ok row0176_ok

def node08_0176 : Tree := .fork row0174 node09_0176
theorem node08_0176_ok : replay ⟨199218,210937,199218,210937⟩ node08_0176 = true :=
  replay_fork (b := ⟨199218,210937,199218,210937⟩) row0174_ok node09_0176_ok

def node07_0176 : Tree := .fork node08_0173 node08_0176
theorem node07_0176_ok : replay ⟨199218,210937,187500,210937⟩ node07_0176 = true :=
  replay_fork (b := ⟨199218,210937,187500,210937⟩) node08_0173_ok node08_0176_ok

def node06_0176 : Tree := .fork node07_0169 node07_0176
theorem node06_0176_ok : replay ⟨187500,210937,187500,210937⟩ node06_0176 = true :=
  replay_fork (b := ⟨187500,210937,187500,210937⟩) node07_0169_ok node07_0176_ok

def node11_0178 : Tree := .fork row0177 row0178
theorem node11_0178_ok : replay ⟨210937,216796,187500,193359⟩ node11_0178 = true :=
  replay_fork (b := ⟨210937,216796,187500,193359⟩) row0177_ok row0178_ok

def node11_0180 : Tree := .fork row0179 row0180
theorem node11_0180_ok : replay ⟨210937,216796,193359,199218⟩ node11_0180 = true :=
  replay_fork (b := ⟨210937,216796,193359,199218⟩) row0179_ok row0180_ok

def node10_0180 : Tree := .fork node11_0178 node11_0180
theorem node10_0180_ok : replay ⟨210937,216796,187500,199218⟩ node10_0180 = true :=
  replay_fork (b := ⟨210937,216796,187500,199218⟩) node11_0178_ok node11_0180_ok

def node11_0182 : Tree := .fork row0181 row0182
theorem node11_0182_ok : replay ⟨216796,222656,187500,193359⟩ node11_0182 = true :=
  replay_fork (b := ⟨216796,222656,187500,193359⟩) row0181_ok row0182_ok

def node11_0184 : Tree := .fork row0183 row0184
theorem node11_0184_ok : replay ⟨216796,222656,193359,199218⟩ node11_0184 = true :=
  replay_fork (b := ⟨216796,222656,193359,199218⟩) row0183_ok row0184_ok

def node10_0184 : Tree := .fork node11_0182 node11_0184
theorem node10_0184_ok : replay ⟨216796,222656,187500,199218⟩ node10_0184 = true :=
  replay_fork (b := ⟨216796,222656,187500,199218⟩) node11_0182_ok node11_0184_ok

def node09_0184 : Tree := .fork node10_0180 node10_0184
theorem node09_0184_ok : replay ⟨210937,222656,187500,199218⟩ node09_0184 = true :=
  replay_fork (b := ⟨210937,222656,187500,199218⟩) node10_0180_ok node10_0184_ok

def node10_0186 : Tree := .fork row0185 row0186
theorem node10_0186_ok : replay ⟨210937,216796,199218,210937⟩ node10_0186 = true :=
  replay_fork (b := ⟨210937,216796,199218,210937⟩) row0185_ok row0186_ok

def node11_0188 : Tree := .fork row0187 row0188
theorem node11_0188_ok : replay ⟨216796,222656,199218,205077⟩ node11_0188 = true :=
  replay_fork (b := ⟨216796,222656,199218,205077⟩) row0187_ok row0188_ok

def node10_0189 : Tree := .fork node11_0188 row0189
theorem node10_0189_ok : replay ⟨216796,222656,199218,210937⟩ node10_0189 = true :=
  replay_fork (b := ⟨216796,222656,199218,210937⟩) node11_0188_ok row0189_ok

def node09_0189 : Tree := .fork node10_0186 node10_0189
theorem node09_0189_ok : replay ⟨210937,222656,199218,210937⟩ node09_0189 = true :=
  replay_fork (b := ⟨210937,222656,199218,210937⟩) node10_0186_ok node10_0189_ok

def node08_0189 : Tree := .fork node09_0184 node09_0189
theorem node08_0189_ok : replay ⟨210937,222656,187500,210937⟩ node08_0189 = true :=
  replay_fork (b := ⟨210937,222656,187500,210937⟩) node09_0184_ok node09_0189_ok

def node11_0191 : Tree := .fork row0190 row0191
theorem node11_0191_ok : replay ⟨222656,228515,187500,193359⟩ node11_0191 = true :=
  replay_fork (b := ⟨222656,228515,187500,193359⟩) row0190_ok row0191_ok

def node11_0193 : Tree := .fork row0192 row0193
theorem node11_0193_ok : replay ⟨222656,228515,193359,199218⟩ node11_0193 = true :=
  replay_fork (b := ⟨222656,228515,193359,199218⟩) row0192_ok row0193_ok

def node10_0193 : Tree := .fork node11_0191 node11_0193
theorem node10_0193_ok : replay ⟨222656,228515,187500,199218⟩ node10_0193 = true :=
  replay_fork (b := ⟨222656,228515,187500,199218⟩) node11_0191_ok node11_0193_ok

def node11_0195 : Tree := .fork row0194 row0195
theorem node11_0195_ok : replay ⟨228515,234375,187500,193359⟩ node11_0195 = true :=
  replay_fork (b := ⟨228515,234375,187500,193359⟩) row0194_ok row0195_ok

def node11_0197 : Tree := .fork row0196 row0197
theorem node11_0197_ok : replay ⟨228515,234375,193359,199218⟩ node11_0197 = true :=
  replay_fork (b := ⟨228515,234375,193359,199218⟩) row0196_ok row0197_ok

def node10_0197 : Tree := .fork node11_0195 node11_0197
theorem node10_0197_ok : replay ⟨228515,234375,187500,199218⟩ node10_0197 = true :=
  replay_fork (b := ⟨228515,234375,187500,199218⟩) node11_0195_ok node11_0197_ok

def node09_0197 : Tree := .fork node10_0193 node10_0197
theorem node09_0197_ok : replay ⟨222656,234375,187500,199218⟩ node09_0197 = true :=
  replay_fork (b := ⟨222656,234375,187500,199218⟩) node10_0193_ok node10_0197_ok

def node11_0199 : Tree := .fork row0198 row0199
theorem node11_0199_ok : replay ⟨222656,228515,199218,205077⟩ node11_0199 = true :=
  replay_fork (b := ⟨222656,228515,199218,205077⟩) row0198_ok row0199_ok

def node12_0201 : Tree := .fork row0200 row0201
theorem node12_0201_ok : replay ⟨222656,228515,205077,208007⟩ node12_0201 = true :=
  replay_fork (b := ⟨222656,228515,205077,208007⟩) row0200_ok row0201_ok

def node12_0203 : Tree := .fork row0202 row0203
theorem node12_0203_ok : replay ⟨222656,228515,208007,210937⟩ node12_0203 = true :=
  replay_fork (b := ⟨222656,228515,208007,210937⟩) row0202_ok row0203_ok

def node11_0203 : Tree := .fork node12_0201 node12_0203
theorem node11_0203_ok : replay ⟨222656,228515,205077,210937⟩ node11_0203 = true :=
  replay_fork (b := ⟨222656,228515,205077,210937⟩) node12_0201_ok node12_0203_ok

def node10_0203 : Tree := .fork node11_0199 node11_0203
theorem node10_0203_ok : replay ⟨222656,228515,199218,210937⟩ node10_0203 = true :=
  replay_fork (b := ⟨222656,228515,199218,210937⟩) node11_0199_ok node11_0203_ok

def node11_0205 : Tree := .fork row0204 row0205
theorem node11_0205_ok : replay ⟨228515,234375,199218,205077⟩ node11_0205 = true :=
  replay_fork (b := ⟨228515,234375,199218,205077⟩) row0204_ok row0205_ok

def node11_0207 : Tree := .fork row0206 row0207
theorem node11_0207_ok : replay ⟨228515,234375,205077,210937⟩ node11_0207 = true :=
  replay_fork (b := ⟨228515,234375,205077,210937⟩) row0206_ok row0207_ok

def node10_0207 : Tree := .fork node11_0205 node11_0207
theorem node10_0207_ok : replay ⟨228515,234375,199218,210937⟩ node10_0207 = true :=
  replay_fork (b := ⟨228515,234375,199218,210937⟩) node11_0205_ok node11_0207_ok

def node09_0207 : Tree := .fork node10_0203 node10_0207
theorem node09_0207_ok : replay ⟨222656,234375,199218,210937⟩ node09_0207 = true :=
  replay_fork (b := ⟨222656,234375,199218,210937⟩) node10_0203_ok node10_0207_ok

def node08_0207 : Tree := .fork node09_0197 node09_0207
theorem node08_0207_ok : replay ⟨222656,234375,187500,210937⟩ node08_0207 = true :=
  replay_fork (b := ⟨222656,234375,187500,210937⟩) node09_0197_ok node09_0207_ok

def node07_0207 : Tree := .fork node08_0189 node08_0207
theorem node07_0207_ok : replay ⟨210937,234375,187500,210937⟩ node07_0207 = true :=
  replay_fork (b := ⟨210937,234375,187500,210937⟩) node08_0189_ok node08_0207_ok

def node09_0210 : Tree := .fork row0209 row0210
theorem node09_0210_ok : replay ⟨216796,222656,210937,222656⟩ node09_0210 = true :=
  replay_fork (b := ⟨216796,222656,210937,222656⟩) row0209_ok row0210_ok

def node08_0210 : Tree := .fork row0208 node09_0210
theorem node08_0210_ok : replay ⟨210937,222656,210937,222656⟩ node08_0210 = true :=
  replay_fork (b := ⟨210937,222656,210937,222656⟩) row0208_ok node09_0210_ok

def node11_0212 : Tree := .fork row0211 row0212
theorem node11_0212_ok : replay ⟨222656,228515,210937,216796⟩ node11_0212 = true :=
  replay_fork (b := ⟨222656,228515,210937,216796⟩) row0211_ok row0212_ok

def node10_0213 : Tree := .fork node11_0212 row0213
theorem node10_0213_ok : replay ⟨222656,228515,210937,222656⟩ node10_0213 = true :=
  replay_fork (b := ⟨222656,228515,210937,222656⟩) node11_0212_ok row0213_ok

def node11_0215 : Tree := .fork row0214 row0215
theorem node11_0215_ok : replay ⟨228515,234375,210937,216796⟩ node11_0215 = true :=
  replay_fork (b := ⟨228515,234375,210937,216796⟩) row0214_ok row0215_ok

def node11_0217 : Tree := .fork row0216 row0217
theorem node11_0217_ok : replay ⟨228515,234375,216796,222656⟩ node11_0217 = true :=
  replay_fork (b := ⟨228515,234375,216796,222656⟩) row0216_ok row0217_ok

def node10_0217 : Tree := .fork node11_0215 node11_0217
theorem node10_0217_ok : replay ⟨228515,234375,210937,222656⟩ node10_0217 = true :=
  replay_fork (b := ⟨228515,234375,210937,222656⟩) node11_0215_ok node11_0217_ok

def node09_0217 : Tree := .fork node10_0213 node10_0217
theorem node09_0217_ok : replay ⟨222656,234375,210937,222656⟩ node09_0217 = true :=
  replay_fork (b := ⟨222656,234375,210937,222656⟩) node10_0213_ok node10_0217_ok

def node10_0220 : Tree := .fork row0219 row0220
theorem node10_0220_ok : replay ⟨228515,234375,222656,234375⟩ node10_0220 = true :=
  replay_fork (b := ⟨228515,234375,222656,234375⟩) row0219_ok row0220_ok

def node09_0220 : Tree := .fork row0218 node10_0220
theorem node09_0220_ok : replay ⟨222656,234375,222656,234375⟩ node09_0220 = true :=
  replay_fork (b := ⟨222656,234375,222656,234375⟩) row0218_ok node10_0220_ok

def node08_0220 : Tree := .fork node09_0217 node09_0220
theorem node08_0220_ok : replay ⟨222656,234375,210937,234375⟩ node08_0220 = true :=
  replay_fork (b := ⟨222656,234375,210937,234375⟩) node09_0217_ok node09_0220_ok

def node07_0220 : Tree := .fork node08_0210 node08_0220
theorem node07_0220_ok : replay ⟨210937,234375,210937,234375⟩ node07_0220 = true :=
  replay_fork (b := ⟨210937,234375,210937,234375⟩) node08_0210_ok node08_0220_ok

def node06_0220 : Tree := .fork node07_0207 node07_0220
theorem node06_0220_ok : replay ⟨210937,234375,187500,234375⟩ node06_0220 = true :=
  replay_fork (b := ⟨210937,234375,187500,234375⟩) node07_0207_ok node07_0220_ok

def node05_0220 : Tree := .fork node06_0176 node06_0220
theorem node05_0220_ok : replay ⟨187500,234375,187500,234375⟩ node05_0220 = true :=
  replay_fork (b := ⟨187500,234375,187500,234375⟩) node06_0176_ok node06_0220_ok

def node12_0222 : Tree := .fork row0221 row0222
theorem node12_0222_ok : replay ⟨234375,240234,187500,193359⟩ node12_0222 = true :=
  replay_fork (b := ⟨234375,240234,187500,193359⟩) row0221_ok row0222_ok

def node12_0224 : Tree := .fork row0223 row0224
theorem node12_0224_ok : replay ⟨234375,240234,193359,199218⟩ node12_0224 = true :=
  replay_fork (b := ⟨234375,240234,193359,199218⟩) row0223_ok row0224_ok

def node11_0224 : Tree := .fork node12_0222 node12_0224
theorem node11_0224_ok : replay ⟨234375,240234,187500,199218⟩ node11_0224 = true :=
  replay_fork (b := ⟨234375,240234,187500,199218⟩) node12_0222_ok node12_0224_ok

def node12_0227 : Tree := .fork row0226 row0227
theorem node12_0227_ok : replay ⟨240234,246093,193359,199218⟩ node12_0227 = true :=
  replay_fork (b := ⟨240234,246093,193359,199218⟩) row0226_ok row0227_ok

def node11_0227 : Tree := .fork row0225 node12_0227
theorem node11_0227_ok : replay ⟨240234,246093,187500,199218⟩ node11_0227 = true :=
  replay_fork (b := ⟨240234,246093,187500,199218⟩) row0225_ok node12_0227_ok

def node10_0227 : Tree := .fork node11_0224 node11_0227
theorem node10_0227_ok : replay ⟨234375,246093,187500,199218⟩ node10_0227 = true :=
  replay_fork (b := ⟨234375,246093,187500,199218⟩) node11_0224_ok node11_0227_ok

def node12_0229 : Tree := .fork row0228 row0229
theorem node12_0229_ok : replay ⟨234375,240234,199218,205077⟩ node12_0229 = true :=
  replay_fork (b := ⟨234375,240234,199218,205077⟩) row0228_ok row0229_ok

def node12_0231 : Tree := .fork row0230 row0231
theorem node12_0231_ok : replay ⟨240234,246093,199218,205077⟩ node12_0231 = true :=
  replay_fork (b := ⟨240234,246093,199218,205077⟩) row0230_ok row0231_ok

def node11_0231 : Tree := .fork node12_0229 node12_0231
theorem node11_0231_ok : replay ⟨234375,246093,199218,205077⟩ node11_0231 = true :=
  replay_fork (b := ⟨234375,246093,199218,205077⟩) node12_0229_ok node12_0231_ok

def node13_0233 : Tree := .fork row0232 row0233
theorem node13_0233_ok : replay ⟨234375,240234,205077,208007⟩ node13_0233 = true :=
  replay_fork (b := ⟨234375,240234,205077,208007⟩) row0232_ok row0233_ok

def node13_0235 : Tree := .fork row0234 row0235
theorem node13_0235_ok : replay ⟨234375,240234,208007,210937⟩ node13_0235 = true :=
  replay_fork (b := ⟨234375,240234,208007,210937⟩) row0234_ok row0235_ok

def node12_0235 : Tree := .fork node13_0233 node13_0235
theorem node12_0235_ok : replay ⟨234375,240234,205077,210937⟩ node12_0235 = true :=
  replay_fork (b := ⟨234375,240234,205077,210937⟩) node13_0233_ok node13_0235_ok

def node13_0237 : Tree := .fork row0236 row0237
theorem node13_0237_ok : replay ⟨240234,246093,205077,208007⟩ node13_0237 = true :=
  replay_fork (b := ⟨240234,246093,205077,208007⟩) row0236_ok row0237_ok

def node13_0239 : Tree := .fork row0238 row0239
theorem node13_0239_ok : replay ⟨240234,246093,208007,210937⟩ node13_0239 = true :=
  replay_fork (b := ⟨240234,246093,208007,210937⟩) row0238_ok row0239_ok

def node12_0239 : Tree := .fork node13_0237 node13_0239
theorem node12_0239_ok : replay ⟨240234,246093,205077,210937⟩ node12_0239 = true :=
  replay_fork (b := ⟨240234,246093,205077,210937⟩) node13_0237_ok node13_0239_ok

def node11_0239 : Tree := .fork node12_0235 node12_0239
theorem node11_0239_ok : replay ⟨234375,246093,205077,210937⟩ node11_0239 = true :=
  replay_fork (b := ⟨234375,246093,205077,210937⟩) node12_0235_ok node12_0239_ok

def node10_0239 : Tree := .fork node11_0231 node11_0239
theorem node10_0239_ok : replay ⟨234375,246093,199218,210937⟩ node10_0239 = true :=
  replay_fork (b := ⟨234375,246093,199218,210937⟩) node11_0231_ok node11_0239_ok

def node09_0239 : Tree := .fork node10_0227 node10_0239
theorem node09_0239_ok : replay ⟨234375,246093,187500,210937⟩ node09_0239 = true :=
  replay_fork (b := ⟨234375,246093,187500,210937⟩) node10_0227_ok node10_0239_ok

def node12_0242 : Tree := .fork row0241 row0242
theorem node12_0242_ok : replay ⟨246093,251952,199218,205077⟩ node12_0242 = true :=
  replay_fork (b := ⟨246093,251952,199218,205077⟩) row0241_ok row0242_ok

def node13_0244 : Tree := .fork row0243 row0244
theorem node13_0244_ok : replay ⟨246093,251952,205077,208007⟩ node13_0244 = true :=
  replay_fork (b := ⟨246093,251952,205077,208007⟩) row0243_ok row0244_ok

def node13_0246 : Tree := .fork row0245 row0246
theorem node13_0246_ok : replay ⟨246093,251952,208007,210937⟩ node13_0246 = true :=
  replay_fork (b := ⟨246093,251952,208007,210937⟩) row0245_ok row0246_ok

def node12_0246 : Tree := .fork node13_0244 node13_0246
theorem node12_0246_ok : replay ⟨246093,251952,205077,210937⟩ node12_0246 = true :=
  replay_fork (b := ⟨246093,251952,205077,210937⟩) node13_0244_ok node13_0246_ok

def node11_0246 : Tree := .fork node12_0242 node12_0246
theorem node11_0246_ok : replay ⟨246093,251952,199218,210937⟩ node11_0246 = true :=
  replay_fork (b := ⟨246093,251952,199218,210937⟩) node12_0242_ok node12_0246_ok

def node12_0249 : Tree := .fork row0248 row0249
theorem node12_0249_ok : replay ⟨251952,257812,205077,210937⟩ node12_0249 = true :=
  replay_fork (b := ⟨251952,257812,205077,210937⟩) row0248_ok row0249_ok

def node11_0249 : Tree := .fork row0247 node12_0249
theorem node11_0249_ok : replay ⟨251952,257812,199218,210937⟩ node11_0249 = true :=
  replay_fork (b := ⟨251952,257812,199218,210937⟩) row0247_ok node12_0249_ok

def node10_0249 : Tree := .fork node11_0246 node11_0249
theorem node10_0249_ok : replay ⟨246093,257812,199218,210937⟩ node10_0249 = true :=
  replay_fork (b := ⟨246093,257812,199218,210937⟩) node11_0246_ok node11_0249_ok

def node09_0249 : Tree := .fork row0240 node10_0249
theorem node09_0249_ok : replay ⟨246093,257812,187500,210937⟩ node09_0249 = true :=
  replay_fork (b := ⟨246093,257812,187500,210937⟩) row0240_ok node10_0249_ok

def node08_0249 : Tree := .fork node09_0239 node09_0249
theorem node08_0249_ok : replay ⟨234375,257812,187500,210937⟩ node08_0249 = true :=
  replay_fork (b := ⟨234375,257812,187500,210937⟩) node09_0239_ok node09_0249_ok

def node12_0251 : Tree := .fork row0250 row0251
theorem node12_0251_ok : replay ⟨234375,240234,210937,216796⟩ node12_0251 = true :=
  replay_fork (b := ⟨234375,240234,210937,216796⟩) row0250_ok row0251_ok

def node12_0253 : Tree := .fork row0252 row0253
theorem node12_0253_ok : replay ⟨240234,246093,210937,216796⟩ node12_0253 = true :=
  replay_fork (b := ⟨240234,246093,210937,216796⟩) row0252_ok row0253_ok

def node11_0253 : Tree := .fork node12_0251 node12_0253
theorem node11_0253_ok : replay ⟨234375,246093,210937,216796⟩ node11_0253 = true :=
  replay_fork (b := ⟨234375,246093,210937,216796⟩) node12_0251_ok node12_0253_ok

def node13_0255 : Tree := .fork row0254 row0255
theorem node13_0255_ok : replay ⟨234375,240234,216796,219726⟩ node13_0255 = true :=
  replay_fork (b := ⟨234375,240234,216796,219726⟩) row0254_ok row0255_ok

def node13_0257 : Tree := .fork row0256 row0257
theorem node13_0257_ok : replay ⟨234375,240234,219726,222656⟩ node13_0257 = true :=
  replay_fork (b := ⟨234375,240234,219726,222656⟩) row0256_ok row0257_ok

def node12_0257 : Tree := .fork node13_0255 node13_0257
theorem node12_0257_ok : replay ⟨234375,240234,216796,222656⟩ node12_0257 = true :=
  replay_fork (b := ⟨234375,240234,216796,222656⟩) node13_0255_ok node13_0257_ok

def node13_0259 : Tree := .fork row0258 row0259
theorem node13_0259_ok : replay ⟨240234,246093,216796,219726⟩ node13_0259 = true :=
  replay_fork (b := ⟨240234,246093,216796,219726⟩) row0258_ok row0259_ok

def node13_0261 : Tree := .fork row0260 row0261
theorem node13_0261_ok : replay ⟨240234,246093,219726,222656⟩ node13_0261 = true :=
  replay_fork (b := ⟨240234,246093,219726,222656⟩) row0260_ok row0261_ok

def node12_0261 : Tree := .fork node13_0259 node13_0261
theorem node12_0261_ok : replay ⟨240234,246093,216796,222656⟩ node12_0261 = true :=
  replay_fork (b := ⟨240234,246093,216796,222656⟩) node13_0259_ok node13_0261_ok

def node11_0261 : Tree := .fork node12_0257 node12_0261
theorem node11_0261_ok : replay ⟨234375,246093,216796,222656⟩ node11_0261 = true :=
  replay_fork (b := ⟨234375,246093,216796,222656⟩) node12_0257_ok node12_0261_ok

def node10_0261 : Tree := .fork node11_0253 node11_0261
theorem node10_0261_ok : replay ⟨234375,246093,210937,222656⟩ node10_0261 = true :=
  replay_fork (b := ⟨234375,246093,210937,222656⟩) node11_0253_ok node11_0261_ok

def node12_0263 : Tree := .fork row0262 row0263
theorem node12_0263_ok : replay ⟨246093,251952,210937,216796⟩ node12_0263 = true :=
  replay_fork (b := ⟨246093,251952,210937,216796⟩) row0262_ok row0263_ok

def node13_0265 : Tree := .fork row0264 row0265
theorem node13_0265_ok : replay ⟨246093,251952,216796,219726⟩ node13_0265 = true :=
  replay_fork (b := ⟨246093,251952,216796,219726⟩) row0264_ok row0265_ok

def node13_0267 : Tree := .fork row0266 row0267
theorem node13_0267_ok : replay ⟨246093,251952,219726,222656⟩ node13_0267 = true :=
  replay_fork (b := ⟨246093,251952,219726,222656⟩) row0266_ok row0267_ok

def node12_0267 : Tree := .fork node13_0265 node13_0267
theorem node12_0267_ok : replay ⟨246093,251952,216796,222656⟩ node12_0267 = true :=
  replay_fork (b := ⟨246093,251952,216796,222656⟩) node13_0265_ok node13_0267_ok

def node11_0267 : Tree := .fork node12_0263 node12_0267
theorem node11_0267_ok : replay ⟨246093,251952,210937,222656⟩ node11_0267 = true :=
  replay_fork (b := ⟨246093,251952,210937,222656⟩) node12_0263_ok node12_0267_ok

def node12_0269 : Tree := .fork row0268 row0269
theorem node12_0269_ok : replay ⟨251952,257812,210937,216796⟩ node12_0269 = true :=
  replay_fork (b := ⟨251952,257812,210937,216796⟩) row0268_ok row0269_ok

def node12_0271 : Tree := .fork row0270 row0271
theorem node12_0271_ok : replay ⟨251952,257812,216796,222656⟩ node12_0271 = true :=
  replay_fork (b := ⟨251952,257812,216796,222656⟩) row0270_ok row0271_ok

def node11_0271 : Tree := .fork node12_0269 node12_0271
theorem node11_0271_ok : replay ⟨251952,257812,210937,222656⟩ node11_0271 = true :=
  replay_fork (b := ⟨251952,257812,210937,222656⟩) node12_0269_ok node12_0271_ok

def node10_0271 : Tree := .fork node11_0267 node11_0271
theorem node10_0271_ok : replay ⟨246093,257812,210937,222656⟩ node10_0271 = true :=
  replay_fork (b := ⟨246093,257812,210937,222656⟩) node11_0267_ok node11_0271_ok

def node09_0271 : Tree := .fork node10_0261 node10_0271
theorem node09_0271_ok : replay ⟨234375,257812,210937,222656⟩ node09_0271 = true :=
  replay_fork (b := ⟨234375,257812,210937,222656⟩) node10_0261_ok node10_0271_ok

def node12_0273 : Tree := .fork row0272 row0273
theorem node12_0273_ok : replay ⟨234375,240234,222656,228515⟩ node12_0273 = true :=
  replay_fork (b := ⟨234375,240234,222656,228515⟩) row0272_ok row0273_ok

def node12_0275 : Tree := .fork row0274 row0275
theorem node12_0275_ok : replay ⟨240234,246093,222656,228515⟩ node12_0275 = true :=
  replay_fork (b := ⟨240234,246093,222656,228515⟩) row0274_ok row0275_ok

def node11_0275 : Tree := .fork node12_0273 node12_0275
theorem node11_0275_ok : replay ⟨234375,246093,222656,228515⟩ node11_0275 = true :=
  replay_fork (b := ⟨234375,246093,222656,228515⟩) node12_0273_ok node12_0275_ok

def node13_0278 : Tree := .fork row0277 row0278
theorem node13_0278_ok : replay ⟨240234,246093,228515,231445⟩ node13_0278 = true :=
  replay_fork (b := ⟨240234,246093,228515,231445⟩) row0277_ok row0278_ok

def node13_0280 : Tree := .fork row0279 row0280
theorem node13_0280_ok : replay ⟨240234,246093,231445,234375⟩ node13_0280 = true :=
  replay_fork (b := ⟨240234,246093,231445,234375⟩) row0279_ok row0280_ok

def node12_0280 : Tree := .fork node13_0278 node13_0280
theorem node12_0280_ok : replay ⟨240234,246093,228515,234375⟩ node12_0280 = true :=
  replay_fork (b := ⟨240234,246093,228515,234375⟩) node13_0278_ok node13_0280_ok

def node11_0280 : Tree := .fork row0276 node12_0280
theorem node11_0280_ok : replay ⟨234375,246093,228515,234375⟩ node11_0280 = true :=
  replay_fork (b := ⟨234375,246093,228515,234375⟩) row0276_ok node12_0280_ok

def node10_0280 : Tree := .fork node11_0275 node11_0280
theorem node10_0280_ok : replay ⟨234375,246093,222656,234375⟩ node10_0280 = true :=
  replay_fork (b := ⟨234375,246093,222656,234375⟩) node11_0275_ok node11_0280_ok

def node12_0282 : Tree := .fork row0281 row0282
theorem node12_0282_ok : replay ⟨246093,251952,222656,228515⟩ node12_0282 = true :=
  replay_fork (b := ⟨246093,251952,222656,228515⟩) row0281_ok row0282_ok

def node13_0284 : Tree := .fork row0283 row0284
theorem node13_0284_ok : replay ⟨246093,251952,228515,231445⟩ node13_0284 = true :=
  replay_fork (b := ⟨246093,251952,228515,231445⟩) row0283_ok row0284_ok

def node13_0286 : Tree := .fork row0285 row0286
theorem node13_0286_ok : replay ⟨246093,251952,231445,234375⟩ node13_0286 = true :=
  replay_fork (b := ⟨246093,251952,231445,234375⟩) row0285_ok row0286_ok

def node12_0286 : Tree := .fork node13_0284 node13_0286
theorem node12_0286_ok : replay ⟨246093,251952,228515,234375⟩ node12_0286 = true :=
  replay_fork (b := ⟨246093,251952,228515,234375⟩) node13_0284_ok node13_0286_ok

def node11_0286 : Tree := .fork node12_0282 node12_0286
theorem node11_0286_ok : replay ⟨246093,251952,222656,234375⟩ node11_0286 = true :=
  replay_fork (b := ⟨246093,251952,222656,234375⟩) node12_0282_ok node12_0286_ok

def node12_0288 : Tree := .fork row0287 row0288
theorem node12_0288_ok : replay ⟨251952,257812,222656,228515⟩ node12_0288 = true :=
  replay_fork (b := ⟨251952,257812,222656,228515⟩) row0287_ok row0288_ok

def node12_0290 : Tree := .fork row0289 row0290
theorem node12_0290_ok : replay ⟨251952,257812,228515,234375⟩ node12_0290 = true :=
  replay_fork (b := ⟨251952,257812,228515,234375⟩) row0289_ok row0290_ok

def node11_0290 : Tree := .fork node12_0288 node12_0290
theorem node11_0290_ok : replay ⟨251952,257812,222656,234375⟩ node11_0290 = true :=
  replay_fork (b := ⟨251952,257812,222656,234375⟩) node12_0288_ok node12_0290_ok

def node10_0290 : Tree := .fork node11_0286 node11_0290
theorem node10_0290_ok : replay ⟨246093,257812,222656,234375⟩ node10_0290 = true :=
  replay_fork (b := ⟨246093,257812,222656,234375⟩) node11_0286_ok node11_0290_ok

def node09_0290 : Tree := .fork node10_0280 node10_0290
theorem node09_0290_ok : replay ⟨234375,257812,222656,234375⟩ node09_0290 = true :=
  replay_fork (b := ⟨234375,257812,222656,234375⟩) node10_0280_ok node10_0290_ok

def node08_0290 : Tree := .fork node09_0271 node09_0290
theorem node08_0290_ok : replay ⟨234375,257812,210937,234375⟩ node08_0290 = true :=
  replay_fork (b := ⟨234375,257812,210937,234375⟩) node09_0271_ok node09_0290_ok

def node07_0290 : Tree := .fork node08_0249 node08_0290
theorem node07_0290_ok : replay ⟨234375,257812,187500,234375⟩ node07_0290 = true :=
  replay_fork (b := ⟨234375,257812,187500,234375⟩) node08_0249_ok node08_0290_ok

def node08_0292 : Tree := .fork row0291 row0292
theorem node08_0292_ok : replay ⟨257812,281250,187500,210937⟩ node08_0292 = true :=
  replay_fork (b := ⟨257812,281250,187500,210937⟩) row0291_ok row0292_ok

def node12_0294 : Tree := .fork row0293 row0294
theorem node12_0294_ok : replay ⟨257812,263671,210937,216796⟩ node12_0294 = true :=
  replay_fork (b := ⟨257812,263671,210937,216796⟩) row0293_ok row0294_ok

def node13_0296 : Tree := .fork row0295 row0296
theorem node13_0296_ok : replay ⟨257812,263671,216796,219726⟩ node13_0296 = true :=
  replay_fork (b := ⟨257812,263671,216796,219726⟩) row0295_ok row0296_ok

def node13_0298 : Tree := .fork row0297 row0298
theorem node13_0298_ok : replay ⟨257812,263671,219726,222656⟩ node13_0298 = true :=
  replay_fork (b := ⟨257812,263671,219726,222656⟩) row0297_ok row0298_ok

def node12_0298 : Tree := .fork node13_0296 node13_0298
theorem node12_0298_ok : replay ⟨257812,263671,216796,222656⟩ node12_0298 = true :=
  replay_fork (b := ⟨257812,263671,216796,222656⟩) node13_0296_ok node13_0298_ok

def node11_0298 : Tree := .fork node12_0294 node12_0298
theorem node11_0298_ok : replay ⟨257812,263671,210937,222656⟩ node11_0298 = true :=
  replay_fork (b := ⟨257812,263671,210937,222656⟩) node12_0294_ok node12_0298_ok

def node12_0300 : Tree := .fork row0299 row0300
theorem node12_0300_ok : replay ⟨263671,269531,210937,216796⟩ node12_0300 = true :=
  replay_fork (b := ⟨263671,269531,210937,216796⟩) row0299_ok row0300_ok

def node12_0302 : Tree := .fork row0301 row0302
theorem node12_0302_ok : replay ⟨263671,269531,216796,222656⟩ node12_0302 = true :=
  replay_fork (b := ⟨263671,269531,216796,222656⟩) row0301_ok row0302_ok

def node11_0302 : Tree := .fork node12_0300 node12_0302
theorem node11_0302_ok : replay ⟨263671,269531,210937,222656⟩ node11_0302 = true :=
  replay_fork (b := ⟨263671,269531,210937,222656⟩) node12_0300_ok node12_0302_ok

def node10_0302 : Tree := .fork node11_0298 node11_0302
theorem node10_0302_ok : replay ⟨257812,269531,210937,222656⟩ node10_0302 = true :=
  replay_fork (b := ⟨257812,269531,210937,222656⟩) node11_0298_ok node11_0302_ok

def node12_0304 : Tree := .fork row0303 row0304
theorem node12_0304_ok : replay ⟨257812,263671,222656,228515⟩ node12_0304 = true :=
  replay_fork (b := ⟨257812,263671,222656,228515⟩) row0303_ok row0304_ok

def node13_0306 : Tree := .fork row0305 row0306
theorem node13_0306_ok : replay ⟨257812,263671,228515,231445⟩ node13_0306 = true :=
  replay_fork (b := ⟨257812,263671,228515,231445⟩) row0305_ok row0306_ok

def node13_0308 : Tree := .fork row0307 row0308
theorem node13_0308_ok : replay ⟨257812,263671,231445,234375⟩ node13_0308 = true :=
  replay_fork (b := ⟨257812,263671,231445,234375⟩) row0307_ok row0308_ok

def node12_0308 : Tree := .fork node13_0306 node13_0308
theorem node12_0308_ok : replay ⟨257812,263671,228515,234375⟩ node12_0308 = true :=
  replay_fork (b := ⟨257812,263671,228515,234375⟩) node13_0306_ok node13_0308_ok

def node11_0308 : Tree := .fork node12_0304 node12_0308
theorem node11_0308_ok : replay ⟨257812,263671,222656,234375⟩ node11_0308 = true :=
  replay_fork (b := ⟨257812,263671,222656,234375⟩) node12_0304_ok node12_0308_ok

def node12_0310 : Tree := .fork row0309 row0310
theorem node12_0310_ok : replay ⟨263671,269531,222656,228515⟩ node12_0310 = true :=
  replay_fork (b := ⟨263671,269531,222656,228515⟩) row0309_ok row0310_ok

def node12_0312 : Tree := .fork row0311 row0312
theorem node12_0312_ok : replay ⟨263671,269531,228515,234375⟩ node12_0312 = true :=
  replay_fork (b := ⟨263671,269531,228515,234375⟩) row0311_ok row0312_ok

def node11_0312 : Tree := .fork node12_0310 node12_0312
theorem node11_0312_ok : replay ⟨263671,269531,222656,234375⟩ node11_0312 = true :=
  replay_fork (b := ⟨263671,269531,222656,234375⟩) node12_0310_ok node12_0312_ok

def node10_0312 : Tree := .fork node11_0308 node11_0312
theorem node10_0312_ok : replay ⟨257812,269531,222656,234375⟩ node10_0312 = true :=
  replay_fork (b := ⟨257812,269531,222656,234375⟩) node11_0308_ok node11_0312_ok

def node09_0312 : Tree := .fork node10_0302 node10_0312
theorem node09_0312_ok : replay ⟨257812,269531,210937,234375⟩ node09_0312 = true :=
  replay_fork (b := ⟨257812,269531,210937,234375⟩) node10_0302_ok node10_0312_ok

def node13_0316 : Tree := .fork row0315 row0316
theorem node13_0316_ok : replay ⟨269531,275390,219726,222656⟩ node13_0316 = true :=
  replay_fork (b := ⟨269531,275390,219726,222656⟩) row0315_ok row0316_ok

def node12_0316 : Tree := .fork row0314 node13_0316
theorem node12_0316_ok : replay ⟨269531,275390,216796,222656⟩ node12_0316 = true :=
  replay_fork (b := ⟨269531,275390,216796,222656⟩) row0314_ok node13_0316_ok

def node11_0316 : Tree := .fork row0313 node12_0316
theorem node11_0316_ok : replay ⟨269531,275390,210937,222656⟩ node11_0316 = true :=
  replay_fork (b := ⟨269531,275390,210937,222656⟩) row0313_ok node12_0316_ok

def node10_0317 : Tree := .fork node11_0316 row0317
theorem node10_0317_ok : replay ⟨269531,281250,210937,222656⟩ node10_0317 = true :=
  replay_fork (b := ⟨269531,281250,210937,222656⟩) node11_0316_ok row0317_ok

def node12_0319 : Tree := .fork row0318 row0319
theorem node12_0319_ok : replay ⟨269531,275390,222656,228515⟩ node12_0319 = true :=
  replay_fork (b := ⟨269531,275390,222656,228515⟩) row0318_ok row0319_ok

def node13_0321 : Tree := .fork row0320 row0321
theorem node13_0321_ok : replay ⟨269531,275390,228515,231445⟩ node13_0321 = true :=
  replay_fork (b := ⟨269531,275390,228515,231445⟩) row0320_ok row0321_ok

def node13_0323 : Tree := .fork row0322 row0323
theorem node13_0323_ok : replay ⟨269531,275390,231445,234375⟩ node13_0323 = true :=
  replay_fork (b := ⟨269531,275390,231445,234375⟩) row0322_ok row0323_ok

def node12_0323 : Tree := .fork node13_0321 node13_0323
theorem node12_0323_ok : replay ⟨269531,275390,228515,234375⟩ node12_0323 = true :=
  replay_fork (b := ⟨269531,275390,228515,234375⟩) node13_0321_ok node13_0323_ok

def node11_0323 : Tree := .fork node12_0319 node12_0323
theorem node11_0323_ok : replay ⟨269531,275390,222656,234375⟩ node11_0323 = true :=
  replay_fork (b := ⟨269531,275390,222656,234375⟩) node12_0319_ok node12_0323_ok

def node12_0325 : Tree := .fork row0324 row0325
theorem node12_0325_ok : replay ⟨275390,281250,222656,228515⟩ node12_0325 = true :=
  replay_fork (b := ⟨275390,281250,222656,228515⟩) row0324_ok row0325_ok

def node12_0327 : Tree := .fork row0326 row0327
theorem node12_0327_ok : replay ⟨275390,281250,228515,234375⟩ node12_0327 = true :=
  replay_fork (b := ⟨275390,281250,228515,234375⟩) row0326_ok row0327_ok

def node11_0327 : Tree := .fork node12_0325 node12_0327
theorem node11_0327_ok : replay ⟨275390,281250,222656,234375⟩ node11_0327 = true :=
  replay_fork (b := ⟨275390,281250,222656,234375⟩) node12_0325_ok node12_0327_ok

def node10_0327 : Tree := .fork node11_0323 node11_0327
theorem node10_0327_ok : replay ⟨269531,281250,222656,234375⟩ node10_0327 = true :=
  replay_fork (b := ⟨269531,281250,222656,234375⟩) node11_0323_ok node11_0327_ok

def node09_0327 : Tree := .fork node10_0317 node10_0327
theorem node09_0327_ok : replay ⟨269531,281250,210937,234375⟩ node09_0327 = true :=
  replay_fork (b := ⟨269531,281250,210937,234375⟩) node10_0317_ok node10_0327_ok

def node08_0327 : Tree := .fork node09_0312 node09_0327
theorem node08_0327_ok : replay ⟨257812,281250,210937,234375⟩ node08_0327 = true :=
  replay_fork (b := ⟨257812,281250,210937,234375⟩) node09_0312_ok node09_0327_ok

def node07_0327 : Tree := .fork node08_0292 node08_0327
theorem node07_0327_ok : replay ⟨257812,281250,187500,234375⟩ node07_0327 = true :=
  replay_fork (b := ⟨257812,281250,187500,234375⟩) node08_0292_ok node08_0327_ok

def node06_0327 : Tree := .fork node07_0290 node07_0327
theorem node06_0327_ok : replay ⟨234375,281250,187500,234375⟩ node06_0327 = true :=
  replay_fork (b := ⟨234375,281250,187500,234375⟩) node07_0290_ok node07_0327_ok

def node09_0330 : Tree := .fork row0329 row0330
theorem node09_0330_ok : replay ⟨240234,246093,234375,246093⟩ node09_0330 = true :=
  replay_fork (b := ⟨240234,246093,234375,246093⟩) row0329_ok row0330_ok

def node08_0330 : Tree := .fork row0328 node09_0330
theorem node08_0330_ok : replay ⟨234375,246093,234375,246093⟩ node08_0330 = true :=
  replay_fork (b := ⟨234375,246093,234375,246093⟩) row0328_ok node09_0330_ok

def node10_0332 : Tree := .fork row0331 row0332
theorem node10_0332_ok : replay ⟨246093,251952,234375,246093⟩ node10_0332 = true :=
  replay_fork (b := ⟨246093,251952,234375,246093⟩) row0331_ok row0332_ok

def node11_0334 : Tree := .fork row0333 row0334
theorem node11_0334_ok : replay ⟨251952,257812,234375,240234⟩ node11_0334 = true :=
  replay_fork (b := ⟨251952,257812,234375,240234⟩) row0333_ok row0334_ok

def node10_0335 : Tree := .fork node11_0334 row0335
theorem node10_0335_ok : replay ⟨251952,257812,234375,246093⟩ node10_0335 = true :=
  replay_fork (b := ⟨251952,257812,234375,246093⟩) node11_0334_ok row0335_ok

def node09_0335 : Tree := .fork node10_0332 node10_0335
theorem node09_0335_ok : replay ⟨246093,257812,234375,246093⟩ node09_0335 = true :=
  replay_fork (b := ⟨246093,257812,234375,246093⟩) node10_0332_ok node10_0335_ok

def node10_0338 : Tree := .fork row0337 row0338
theorem node10_0338_ok : replay ⟨251952,257812,246093,257812⟩ node10_0338 = true :=
  replay_fork (b := ⟨251952,257812,246093,257812⟩) row0337_ok row0338_ok

def node09_0338 : Tree := .fork row0336 node10_0338
theorem node09_0338_ok : replay ⟨246093,257812,246093,257812⟩ node09_0338 = true :=
  replay_fork (b := ⟨246093,257812,246093,257812⟩) row0336_ok node10_0338_ok

def node08_0338 : Tree := .fork node09_0335 node09_0338
theorem node08_0338_ok : replay ⟨246093,257812,234375,257812⟩ node08_0338 = true :=
  replay_fork (b := ⟨246093,257812,234375,257812⟩) node09_0335_ok node09_0338_ok

def node07_0338 : Tree := .fork node08_0330 node08_0338
theorem node07_0338_ok : replay ⟨234375,257812,234375,257812⟩ node07_0338 = true :=
  replay_fork (b := ⟨234375,257812,234375,257812⟩) node08_0330_ok node08_0338_ok

def node12_0340 : Tree := .fork row0339 row0340
theorem node12_0340_ok : replay ⟨257812,263671,234375,240234⟩ node12_0340 = true :=
  replay_fork (b := ⟨257812,263671,234375,240234⟩) row0339_ok row0340_ok

def node11_0341 : Tree := .fork node12_0340 row0341
theorem node11_0341_ok : replay ⟨257812,263671,234375,246093⟩ node11_0341 = true :=
  replay_fork (b := ⟨257812,263671,234375,246093⟩) node12_0340_ok row0341_ok

def node12_0343 : Tree := .fork row0342 row0343
theorem node12_0343_ok : replay ⟨263671,269531,234375,240234⟩ node12_0343 = true :=
  replay_fork (b := ⟨263671,269531,234375,240234⟩) row0342_ok row0343_ok

def node12_0345 : Tree := .fork row0344 row0345
theorem node12_0345_ok : replay ⟨263671,269531,240234,246093⟩ node12_0345 = true :=
  replay_fork (b := ⟨263671,269531,240234,246093⟩) row0344_ok row0345_ok

def node11_0345 : Tree := .fork node12_0343 node12_0345
theorem node11_0345_ok : replay ⟨263671,269531,234375,246093⟩ node11_0345 = true :=
  replay_fork (b := ⟨263671,269531,234375,246093⟩) node12_0343_ok node12_0345_ok

def node10_0345 : Tree := .fork node11_0341 node11_0345
theorem node10_0345_ok : replay ⟨257812,269531,234375,246093⟩ node10_0345 = true :=
  replay_fork (b := ⟨257812,269531,234375,246093⟩) node11_0341_ok node11_0345_ok

def node11_0347 : Tree := .fork row0346 row0347
theorem node11_0347_ok : replay ⟨257812,263671,246093,257812⟩ node11_0347 = true :=
  replay_fork (b := ⟨257812,263671,246093,257812⟩) row0346_ok row0347_ok

def node11_0349 : Tree := .fork row0348 row0349
theorem node11_0349_ok : replay ⟨263671,269531,246093,257812⟩ node11_0349 = true :=
  replay_fork (b := ⟨263671,269531,246093,257812⟩) row0348_ok row0349_ok

def node10_0349 : Tree := .fork node11_0347 node11_0349
theorem node10_0349_ok : replay ⟨257812,269531,246093,257812⟩ node10_0349 = true :=
  replay_fork (b := ⟨257812,269531,246093,257812⟩) node11_0347_ok node11_0349_ok

def node09_0349 : Tree := .fork node10_0345 node10_0349
theorem node09_0349_ok : replay ⟨257812,269531,234375,257812⟩ node09_0349 = true :=
  replay_fork (b := ⟨257812,269531,234375,257812⟩) node10_0345_ok node10_0349_ok

def node12_0351 : Tree := .fork row0350 row0351
theorem node12_0351_ok : replay ⟨269531,275390,234375,240234⟩ node12_0351 = true :=
  replay_fork (b := ⟨269531,275390,234375,240234⟩) row0350_ok row0351_ok

def node12_0353 : Tree := .fork row0352 row0353
theorem node12_0353_ok : replay ⟨269531,275390,240234,246093⟩ node12_0353 = true :=
  replay_fork (b := ⟨269531,275390,240234,246093⟩) row0352_ok row0353_ok

def node11_0353 : Tree := .fork node12_0351 node12_0353
theorem node11_0353_ok : replay ⟨269531,275390,234375,246093⟩ node11_0353 = true :=
  replay_fork (b := ⟨269531,275390,234375,246093⟩) node12_0351_ok node12_0353_ok

def node12_0355 : Tree := .fork row0354 row0355
theorem node12_0355_ok : replay ⟨275390,281250,234375,240234⟩ node12_0355 = true :=
  replay_fork (b := ⟨275390,281250,234375,240234⟩) row0354_ok row0355_ok

def node12_0357 : Tree := .fork row0356 row0357
theorem node12_0357_ok : replay ⟨275390,281250,240234,246093⟩ node12_0357 = true :=
  replay_fork (b := ⟨275390,281250,240234,246093⟩) row0356_ok row0357_ok

def node11_0357 : Tree := .fork node12_0355 node12_0357
theorem node11_0357_ok : replay ⟨275390,281250,234375,246093⟩ node11_0357 = true :=
  replay_fork (b := ⟨275390,281250,234375,246093⟩) node12_0355_ok node12_0357_ok

def node10_0357 : Tree := .fork node11_0353 node11_0357
theorem node10_0357_ok : replay ⟨269531,281250,234375,246093⟩ node10_0357 = true :=
  replay_fork (b := ⟨269531,281250,234375,246093⟩) node11_0353_ok node11_0357_ok

def node11_0359 : Tree := .fork row0358 row0359
theorem node11_0359_ok : replay ⟨269531,275390,246093,257812⟩ node11_0359 = true :=
  replay_fork (b := ⟨269531,275390,246093,257812⟩) row0358_ok row0359_ok

def node11_0361 : Tree := .fork row0360 row0361
theorem node11_0361_ok : replay ⟨275390,281250,246093,257812⟩ node11_0361 = true :=
  replay_fork (b := ⟨275390,281250,246093,257812⟩) row0360_ok row0361_ok

def node10_0361 : Tree := .fork node11_0359 node11_0361
theorem node10_0361_ok : replay ⟨269531,281250,246093,257812⟩ node10_0361 = true :=
  replay_fork (b := ⟨269531,281250,246093,257812⟩) node11_0359_ok node11_0361_ok

def node09_0361 : Tree := .fork node10_0357 node10_0361
theorem node09_0361_ok : replay ⟨269531,281250,234375,257812⟩ node09_0361 = true :=
  replay_fork (b := ⟨269531,281250,234375,257812⟩) node10_0357_ok node10_0361_ok

def node08_0361 : Tree := .fork node09_0349 node09_0361
theorem node08_0361_ok : replay ⟨257812,281250,234375,257812⟩ node08_0361 = true :=
  replay_fork (b := ⟨257812,281250,234375,257812⟩) node09_0349_ok node09_0361_ok

def node10_0364 : Tree := .fork row0363 row0364
theorem node10_0364_ok : replay ⟨263671,269531,257812,269531⟩ node10_0364 = true :=
  replay_fork (b := ⟨263671,269531,257812,269531⟩) row0363_ok row0364_ok

def node09_0364 : Tree := .fork row0362 node10_0364
theorem node09_0364_ok : replay ⟨257812,269531,257812,269531⟩ node09_0364 = true :=
  replay_fork (b := ⟨257812,269531,257812,269531⟩) row0362_ok node10_0364_ok

def node11_0366 : Tree := .fork row0365 row0366
theorem node11_0366_ok : replay ⟨269531,275390,257812,269531⟩ node11_0366 = true :=
  replay_fork (b := ⟨269531,275390,257812,269531⟩) row0365_ok row0366_ok

def node11_0368 : Tree := .fork row0367 row0368
theorem node11_0368_ok : replay ⟨275390,281250,257812,269531⟩ node11_0368 = true :=
  replay_fork (b := ⟨275390,281250,257812,269531⟩) row0367_ok row0368_ok

def node10_0368 : Tree := .fork node11_0366 node11_0368
theorem node10_0368_ok : replay ⟨269531,281250,257812,269531⟩ node10_0368 = true :=
  replay_fork (b := ⟨269531,281250,257812,269531⟩) node11_0366_ok node11_0368_ok

def node11_0371 : Tree := .fork row0370 row0371
theorem node11_0371_ok : replay ⟨275390,281250,269531,281250⟩ node11_0371 = true :=
  replay_fork (b := ⟨275390,281250,269531,281250⟩) row0370_ok row0371_ok

def node10_0371 : Tree := .fork row0369 node11_0371
theorem node10_0371_ok : replay ⟨269531,281250,269531,281250⟩ node10_0371 = true :=
  replay_fork (b := ⟨269531,281250,269531,281250⟩) row0369_ok node11_0371_ok

def node09_0371 : Tree := .fork node10_0368 node10_0371
theorem node09_0371_ok : replay ⟨269531,281250,257812,281250⟩ node09_0371 = true :=
  replay_fork (b := ⟨269531,281250,257812,281250⟩) node10_0368_ok node10_0371_ok

def node08_0371 : Tree := .fork node09_0364 node09_0371
theorem node08_0371_ok : replay ⟨257812,281250,257812,281250⟩ node08_0371 = true :=
  replay_fork (b := ⟨257812,281250,257812,281250⟩) node09_0364_ok node09_0371_ok

def node07_0371 : Tree := .fork node08_0361 node08_0371
theorem node07_0371_ok : replay ⟨257812,281250,234375,281250⟩ node07_0371 = true :=
  replay_fork (b := ⟨257812,281250,234375,281250⟩) node08_0361_ok node08_0371_ok

def node06_0371 : Tree := .fork node07_0338 node07_0371
theorem node06_0371_ok : replay ⟨234375,281250,234375,281250⟩ node06_0371 = true :=
  replay_fork (b := ⟨234375,281250,234375,281250⟩) node07_0338_ok node07_0371_ok

def node05_0371 : Tree := .fork node06_0327 node06_0371
theorem node05_0371_ok : replay ⟨234375,281250,187500,281250⟩ node05_0371 = true :=
  replay_fork (b := ⟨234375,281250,187500,281250⟩) node06_0327_ok node06_0371_ok

def node04_0371 : Tree := .fork node05_0220 node05_0371
theorem node04_0371_ok : replay ⟨187500,281250,187500,281250⟩ node04_0371 = true :=
  replay_fork (b := ⟨187500,281250,187500,281250⟩) node05_0220_ok node05_0371_ok

def node14_0376 : Tree := .fork row0375 row0376
theorem node14_0376_ok : replay ⟨281250,287109,228515,231445⟩ node14_0376 = true :=
  replay_fork (b := ⟨281250,287109,228515,231445⟩) row0375_ok row0376_ok

def node14_0378 : Tree := .fork row0377 row0378
theorem node14_0378_ok : replay ⟨281250,287109,231445,234375⟩ node14_0378 = true :=
  replay_fork (b := ⟨281250,287109,231445,234375⟩) row0377_ok row0378_ok

def node13_0378 : Tree := .fork node14_0376 node14_0378
theorem node13_0378_ok : replay ⟨281250,287109,228515,234375⟩ node13_0378 = true :=
  replay_fork (b := ⟨281250,287109,228515,234375⟩) node14_0376_ok node14_0378_ok

def node12_0379 : Tree := .fork node13_0378 row0379
theorem node12_0379_ok : replay ⟨281250,292968,228515,234375⟩ node12_0379 = true :=
  replay_fork (b := ⟨281250,292968,228515,234375⟩) node13_0378_ok row0379_ok

def node11_0379 : Tree := .fork row0374 node12_0379
theorem node11_0379_ok : replay ⟨281250,292968,222656,234375⟩ node11_0379 = true :=
  replay_fork (b := ⟨281250,292968,222656,234375⟩) row0374_ok node12_0379_ok

def node10_0380 : Tree := .fork node11_0379 row0380
theorem node10_0380_ok : replay ⟨281250,304687,222656,234375⟩ node10_0380 = true :=
  replay_fork (b := ⟨281250,304687,222656,234375⟩) node11_0379_ok row0380_ok

def node09_0380 : Tree := .fork row0373 node10_0380
theorem node09_0380_ok : replay ⟨281250,304687,210937,234375⟩ node09_0380 = true :=
  replay_fork (b := ⟨281250,304687,210937,234375⟩) row0373_ok node10_0380_ok

def node08_0380 : Tree := .fork row0372 node09_0380
theorem node08_0380_ok : replay ⟨281250,304687,187500,234375⟩ node08_0380 = true :=
  replay_fork (b := ⟨281250,304687,187500,234375⟩) row0372_ok node09_0380_ok

def node07_0381 : Tree := .fork node08_0380 row0381
theorem node07_0381_ok : replay ⟨281250,328125,187500,234375⟩ node07_0381 = true :=
  replay_fork (b := ⟨281250,328125,187500,234375⟩) node08_0380_ok row0381_ok

def node13_0383 : Tree := .fork row0382 row0383
theorem node13_0383_ok : replay ⟨281250,287109,234375,240234⟩ node13_0383 = true :=
  replay_fork (b := ⟨281250,287109,234375,240234⟩) row0382_ok row0383_ok

def node13_0385 : Tree := .fork row0384 row0385
theorem node13_0385_ok : replay ⟨281250,287109,240234,246093⟩ node13_0385 = true :=
  replay_fork (b := ⟨281250,287109,240234,246093⟩) row0384_ok row0385_ok

def node12_0385 : Tree := .fork node13_0383 node13_0385
theorem node12_0385_ok : replay ⟨281250,287109,234375,246093⟩ node12_0385 = true :=
  replay_fork (b := ⟨281250,287109,234375,246093⟩) node13_0383_ok node13_0385_ok

def node13_0387 : Tree := .fork row0386 row0387
theorem node13_0387_ok : replay ⟨287109,292968,234375,240234⟩ node13_0387 = true :=
  replay_fork (b := ⟨287109,292968,234375,240234⟩) row0386_ok row0387_ok

def node13_0389 : Tree := .fork row0388 row0389
theorem node13_0389_ok : replay ⟨287109,292968,240234,246093⟩ node13_0389 = true :=
  replay_fork (b := ⟨287109,292968,240234,246093⟩) row0388_ok row0389_ok

def node12_0389 : Tree := .fork node13_0387 node13_0389
theorem node12_0389_ok : replay ⟨287109,292968,234375,246093⟩ node12_0389 = true :=
  replay_fork (b := ⟨287109,292968,234375,246093⟩) node13_0387_ok node13_0389_ok

def node11_0389 : Tree := .fork node12_0385 node12_0389
theorem node11_0389_ok : replay ⟨281250,292968,234375,246093⟩ node11_0389 = true :=
  replay_fork (b := ⟨281250,292968,234375,246093⟩) node12_0385_ok node12_0389_ok

def node12_0391 : Tree := .fork row0390 row0391
theorem node12_0391_ok : replay ⟨281250,292968,246093,251952⟩ node12_0391 = true :=
  replay_fork (b := ⟨281250,292968,246093,251952⟩) row0390_ok row0391_ok

def node12_0393 : Tree := .fork row0392 row0393
theorem node12_0393_ok : replay ⟨281250,292968,251952,257812⟩ node12_0393 = true :=
  replay_fork (b := ⟨281250,292968,251952,257812⟩) row0392_ok row0393_ok

def node11_0393 : Tree := .fork node12_0391 node12_0393
theorem node11_0393_ok : replay ⟨281250,292968,246093,257812⟩ node11_0393 = true :=
  replay_fork (b := ⟨281250,292968,246093,257812⟩) node12_0391_ok node12_0393_ok

def node10_0393 : Tree := .fork node11_0389 node11_0393
theorem node10_0393_ok : replay ⟨281250,292968,234375,257812⟩ node10_0393 = true :=
  replay_fork (b := ⟨281250,292968,234375,257812⟩) node11_0389_ok node11_0393_ok

def node12_0395 : Tree := .fork row0394 row0395
theorem node12_0395_ok : replay ⟨292968,298827,234375,246093⟩ node12_0395 = true :=
  replay_fork (b := ⟨292968,298827,234375,246093⟩) row0394_ok row0395_ok

def node11_0396 : Tree := .fork node12_0395 row0396
theorem node11_0396_ok : replay ⟨292968,304687,234375,246093⟩ node11_0396 = true :=
  replay_fork (b := ⟨292968,304687,234375,246093⟩) node12_0395_ok row0396_ok

def node12_0398 : Tree := .fork row0397 row0398
theorem node12_0398_ok : replay ⟨292968,298827,246093,257812⟩ node12_0398 = true :=
  replay_fork (b := ⟨292968,298827,246093,257812⟩) row0397_ok row0398_ok

def node12_0400 : Tree := .fork row0399 row0400
theorem node12_0400_ok : replay ⟨298827,304687,246093,257812⟩ node12_0400 = true :=
  replay_fork (b := ⟨298827,304687,246093,257812⟩) row0399_ok row0400_ok

def node11_0400 : Tree := .fork node12_0398 node12_0400
theorem node11_0400_ok : replay ⟨292968,304687,246093,257812⟩ node11_0400 = true :=
  replay_fork (b := ⟨292968,304687,246093,257812⟩) node12_0398_ok node12_0400_ok

def node10_0400 : Tree := .fork node11_0396 node11_0400
theorem node10_0400_ok : replay ⟨292968,304687,234375,257812⟩ node10_0400 = true :=
  replay_fork (b := ⟨292968,304687,234375,257812⟩) node11_0396_ok node11_0400_ok

def node09_0400 : Tree := .fork node10_0393 node10_0400
theorem node09_0400_ok : replay ⟨281250,304687,234375,257812⟩ node09_0400 = true :=
  replay_fork (b := ⟨281250,304687,234375,257812⟩) node10_0393_ok node10_0400_ok

def node12_0402 : Tree := .fork row0401 row0402
theorem node12_0402_ok : replay ⟨281250,292968,257812,263671⟩ node12_0402 = true :=
  replay_fork (b := ⟨281250,292968,257812,263671⟩) row0401_ok row0402_ok

def node12_0404 : Tree := .fork row0403 row0404
theorem node12_0404_ok : replay ⟨281250,292968,263671,269531⟩ node12_0404 = true :=
  replay_fork (b := ⟨281250,292968,263671,269531⟩) row0403_ok row0404_ok

def node11_0404 : Tree := .fork node12_0402 node12_0404
theorem node11_0404_ok : replay ⟨281250,292968,257812,269531⟩ node11_0404 = true :=
  replay_fork (b := ⟨281250,292968,257812,269531⟩) node12_0402_ok node12_0404_ok

def node12_0406 : Tree := .fork row0405 row0406
theorem node12_0406_ok : replay ⟨292968,298827,257812,269531⟩ node12_0406 = true :=
  replay_fork (b := ⟨292968,298827,257812,269531⟩) row0405_ok row0406_ok

def node12_0408 : Tree := .fork row0407 row0408
theorem node12_0408_ok : replay ⟨298827,304687,257812,269531⟩ node12_0408 = true :=
  replay_fork (b := ⟨298827,304687,257812,269531⟩) row0407_ok row0408_ok

def node11_0408 : Tree := .fork node12_0406 node12_0408
theorem node11_0408_ok : replay ⟨292968,304687,257812,269531⟩ node11_0408 = true :=
  replay_fork (b := ⟨292968,304687,257812,269531⟩) node12_0406_ok node12_0408_ok

def node10_0408 : Tree := .fork node11_0404 node11_0408
theorem node10_0408_ok : replay ⟨281250,304687,257812,269531⟩ node10_0408 = true :=
  replay_fork (b := ⟨281250,304687,257812,269531⟩) node11_0404_ok node11_0408_ok

def node12_0410 : Tree := .fork row0409 row0410
theorem node12_0410_ok : replay ⟨281250,292968,269531,275390⟩ node12_0410 = true :=
  replay_fork (b := ⟨281250,292968,269531,275390⟩) row0409_ok row0410_ok

def node12_0412 : Tree := .fork row0411 row0412
theorem node12_0412_ok : replay ⟨281250,292968,275390,281250⟩ node12_0412 = true :=
  replay_fork (b := ⟨281250,292968,275390,281250⟩) row0411_ok row0412_ok

def node11_0412 : Tree := .fork node12_0410 node12_0412
theorem node11_0412_ok : replay ⟨281250,292968,269531,281250⟩ node11_0412 = true :=
  replay_fork (b := ⟨281250,292968,269531,281250⟩) node12_0410_ok node12_0412_ok

def node12_0414 : Tree := .fork row0413 row0414
theorem node12_0414_ok : replay ⟨292968,298827,269531,281250⟩ node12_0414 = true :=
  replay_fork (b := ⟨292968,298827,269531,281250⟩) row0413_ok row0414_ok

def node12_0416 : Tree := .fork row0415 row0416
theorem node12_0416_ok : replay ⟨298827,304687,269531,281250⟩ node12_0416 = true :=
  replay_fork (b := ⟨298827,304687,269531,281250⟩) row0415_ok row0416_ok

def node11_0416 : Tree := .fork node12_0414 node12_0416
theorem node11_0416_ok : replay ⟨292968,304687,269531,281250⟩ node11_0416 = true :=
  replay_fork (b := ⟨292968,304687,269531,281250⟩) node12_0414_ok node12_0416_ok

def node10_0416 : Tree := .fork node11_0412 node11_0416
theorem node10_0416_ok : replay ⟨281250,304687,269531,281250⟩ node10_0416 = true :=
  replay_fork (b := ⟨281250,304687,269531,281250⟩) node11_0412_ok node11_0416_ok

def node09_0416 : Tree := .fork node10_0408 node10_0416
theorem node09_0416_ok : replay ⟨281250,304687,257812,281250⟩ node09_0416 = true :=
  replay_fork (b := ⟨281250,304687,257812,281250⟩) node10_0408_ok node10_0416_ok

def node08_0416 : Tree := .fork node09_0400 node09_0416
theorem node08_0416_ok : replay ⟨281250,304687,234375,281250⟩ node08_0416 = true :=
  replay_fork (b := ⟨281250,304687,234375,281250⟩) node09_0400_ok node09_0416_ok

def node12_0419 : Tree := .fork row0418 row0419
theorem node12_0419_ok : replay ⟨304687,310546,246093,257812⟩ node12_0419 = true :=
  replay_fork (b := ⟨304687,310546,246093,257812⟩) row0418_ok row0419_ok

def node12_0421 : Tree := .fork row0420 row0421
theorem node12_0421_ok : replay ⟨310546,316406,246093,257812⟩ node12_0421 = true :=
  replay_fork (b := ⟨310546,316406,246093,257812⟩) row0420_ok row0421_ok

def node11_0421 : Tree := .fork node12_0419 node12_0421
theorem node11_0421_ok : replay ⟨304687,316406,246093,257812⟩ node11_0421 = true :=
  replay_fork (b := ⟨304687,316406,246093,257812⟩) node12_0419_ok node12_0421_ok

def node10_0421 : Tree := .fork row0417 node11_0421
theorem node10_0421_ok : replay ⟨304687,316406,234375,257812⟩ node10_0421 = true :=
  replay_fork (b := ⟨304687,316406,234375,257812⟩) row0417_ok node11_0421_ok

def node09_0422 : Tree := .fork node10_0421 row0422
theorem node09_0422_ok : replay ⟨304687,328125,234375,257812⟩ node09_0422 = true :=
  replay_fork (b := ⟨304687,328125,234375,257812⟩) node10_0421_ok row0422_ok

def node12_0424 : Tree := .fork row0423 row0424
theorem node12_0424_ok : replay ⟨304687,310546,257812,269531⟩ node12_0424 = true :=
  replay_fork (b := ⟨304687,310546,257812,269531⟩) row0423_ok row0424_ok

def node12_0426 : Tree := .fork row0425 row0426
theorem node12_0426_ok : replay ⟨310546,316406,257812,269531⟩ node12_0426 = true :=
  replay_fork (b := ⟨310546,316406,257812,269531⟩) row0425_ok row0426_ok

def node11_0426 : Tree := .fork node12_0424 node12_0426
theorem node11_0426_ok : replay ⟨304687,316406,257812,269531⟩ node11_0426 = true :=
  replay_fork (b := ⟨304687,316406,257812,269531⟩) node12_0424_ok node12_0426_ok

def node12_0428 : Tree := .fork row0427 row0428
theorem node12_0428_ok : replay ⟨304687,310546,269531,281250⟩ node12_0428 = true :=
  replay_fork (b := ⟨304687,310546,269531,281250⟩) row0427_ok row0428_ok

def node12_0430 : Tree := .fork row0429 row0430
theorem node12_0430_ok : replay ⟨310546,316406,269531,281250⟩ node12_0430 = true :=
  replay_fork (b := ⟨310546,316406,269531,281250⟩) row0429_ok row0430_ok

def node11_0430 : Tree := .fork node12_0428 node12_0430
theorem node11_0430_ok : replay ⟨304687,316406,269531,281250⟩ node11_0430 = true :=
  replay_fork (b := ⟨304687,316406,269531,281250⟩) node12_0428_ok node12_0430_ok

def node10_0430 : Tree := .fork node11_0426 node11_0430
theorem node10_0430_ok : replay ⟨304687,316406,257812,281250⟩ node10_0430 = true :=
  replay_fork (b := ⟨304687,316406,257812,281250⟩) node11_0426_ok node11_0430_ok

def node12_0432 : Tree := .fork row0431 row0432
theorem node12_0432_ok : replay ⟨316406,322265,257812,269531⟩ node12_0432 = true :=
  replay_fork (b := ⟨316406,322265,257812,269531⟩) row0431_ok row0432_ok

def node12_0434 : Tree := .fork row0433 row0434
theorem node12_0434_ok : replay ⟨322265,328125,257812,269531⟩ node12_0434 = true :=
  replay_fork (b := ⟨322265,328125,257812,269531⟩) row0433_ok row0434_ok

def node11_0434 : Tree := .fork node12_0432 node12_0434
theorem node11_0434_ok : replay ⟨316406,328125,257812,269531⟩ node11_0434 = true :=
  replay_fork (b := ⟨316406,328125,257812,269531⟩) node12_0432_ok node12_0434_ok

def node12_0436 : Tree := .fork row0435 row0436
theorem node12_0436_ok : replay ⟨316406,322265,269531,281250⟩ node12_0436 = true :=
  replay_fork (b := ⟨316406,322265,269531,281250⟩) row0435_ok row0436_ok

def node12_0438 : Tree := .fork row0437 row0438
theorem node12_0438_ok : replay ⟨322265,328125,269531,281250⟩ node12_0438 = true :=
  replay_fork (b := ⟨322265,328125,269531,281250⟩) row0437_ok row0438_ok

def node11_0438 : Tree := .fork node12_0436 node12_0438
theorem node11_0438_ok : replay ⟨316406,328125,269531,281250⟩ node11_0438 = true :=
  replay_fork (b := ⟨316406,328125,269531,281250⟩) node12_0436_ok node12_0438_ok

def node10_0438 : Tree := .fork node11_0434 node11_0438
theorem node10_0438_ok : replay ⟨316406,328125,257812,281250⟩ node10_0438 = true :=
  replay_fork (b := ⟨316406,328125,257812,281250⟩) node11_0434_ok node11_0438_ok

def node09_0438 : Tree := .fork node10_0430 node10_0438
theorem node09_0438_ok : replay ⟨304687,328125,257812,281250⟩ node09_0438 = true :=
  replay_fork (b := ⟨304687,328125,257812,281250⟩) node10_0430_ok node10_0438_ok

def node08_0438 : Tree := .fork node09_0422 node09_0438
theorem node08_0438_ok : replay ⟨304687,328125,234375,281250⟩ node08_0438 = true :=
  replay_fork (b := ⟨304687,328125,234375,281250⟩) node09_0422_ok node09_0438_ok

def node07_0438 : Tree := .fork node08_0416 node08_0438
theorem node07_0438_ok : replay ⟨281250,328125,234375,281250⟩ node07_0438 = true :=
  replay_fork (b := ⟨281250,328125,234375,281250⟩) node08_0416_ok node08_0438_ok

def node06_0438 : Tree := .fork node07_0381 node07_0438
theorem node06_0438_ok : replay ⟨281250,328125,187500,281250⟩ node06_0438 = true :=
  replay_fork (b := ⟨281250,328125,187500,281250⟩) node07_0381_ok node07_0438_ok

def node12_0443 : Tree := .fork row0442 row0443
theorem node12_0443_ok : replay ⟨328125,339843,269531,275390⟩ node12_0443 = true :=
  replay_fork (b := ⟨328125,339843,269531,275390⟩) row0442_ok row0443_ok

def node12_0445 : Tree := .fork row0444 row0445
theorem node12_0445_ok : replay ⟨328125,339843,275390,281250⟩ node12_0445 = true :=
  replay_fork (b := ⟨328125,339843,275390,281250⟩) row0444_ok row0445_ok

def node11_0445 : Tree := .fork node12_0443 node12_0445
theorem node11_0445_ok : replay ⟨328125,339843,269531,281250⟩ node11_0445 = true :=
  replay_fork (b := ⟨328125,339843,269531,281250⟩) node12_0443_ok node12_0445_ok

def node10_0446 : Tree := .fork node11_0445 row0446
theorem node10_0446_ok : replay ⟨328125,351562,269531,281250⟩ node10_0446 = true :=
  replay_fork (b := ⟨328125,351562,269531,281250⟩) node11_0445_ok row0446_ok

def node09_0446 : Tree := .fork row0441 node10_0446
theorem node09_0446_ok : replay ⟨328125,351562,257812,281250⟩ node09_0446 = true :=
  replay_fork (b := ⟨328125,351562,257812,281250⟩) row0441_ok node10_0446_ok

def node08_0446 : Tree := .fork row0440 node09_0446
theorem node08_0446_ok : replay ⟨328125,351562,234375,281250⟩ node08_0446 = true :=
  replay_fork (b := ⟨328125,351562,234375,281250⟩) row0440_ok node09_0446_ok

def node07_0447 : Tree := .fork node08_0446 row0447
theorem node07_0447_ok : replay ⟨328125,375000,234375,281250⟩ node07_0447 = true :=
  replay_fork (b := ⟨328125,375000,234375,281250⟩) node08_0446_ok row0447_ok

def node06_0447 : Tree := .fork row0439 node07_0447
theorem node06_0447_ok : replay ⟨328125,375000,187500,281250⟩ node06_0447 = true :=
  replay_fork (b := ⟨328125,375000,187500,281250⟩) row0439_ok node07_0447_ok

def node05_0447 : Tree := .fork node06_0438 node06_0447
theorem node05_0447_ok : replay ⟨281250,375000,187500,281250⟩ node05_0447 = true :=
  replay_fork (b := ⟨281250,375000,187500,281250⟩) node06_0438_ok node06_0447_ok

def node09_0450 : Tree := .fork row0449 row0450
theorem node09_0450_ok : replay ⟨287109,292968,281250,292968⟩ node09_0450 = true :=
  replay_fork (b := ⟨287109,292968,281250,292968⟩) row0449_ok row0450_ok

def node08_0450 : Tree := .fork row0448 node09_0450
theorem node08_0450_ok : replay ⟨281250,292968,281250,292968⟩ node08_0450 = true :=
  replay_fork (b := ⟨281250,292968,281250,292968⟩) row0448_ok node09_0450_ok

def node10_0452 : Tree := .fork row0451 row0452
theorem node10_0452_ok : replay ⟨292968,298827,281250,292968⟩ node10_0452 = true :=
  replay_fork (b := ⟨292968,298827,281250,292968⟩) row0451_ok row0452_ok

def node10_0454 : Tree := .fork row0453 row0454
theorem node10_0454_ok : replay ⟨298827,304687,281250,292968⟩ node10_0454 = true :=
  replay_fork (b := ⟨298827,304687,281250,292968⟩) row0453_ok row0454_ok

def node09_0454 : Tree := .fork node10_0452 node10_0454
theorem node09_0454_ok : replay ⟨292968,304687,281250,292968⟩ node09_0454 = true :=
  replay_fork (b := ⟨292968,304687,281250,292968⟩) node10_0452_ok node10_0454_ok

def node10_0457 : Tree := .fork row0456 row0457
theorem node10_0457_ok : replay ⟨298827,304687,292968,304687⟩ node10_0457 = true :=
  replay_fork (b := ⟨298827,304687,292968,304687⟩) row0456_ok row0457_ok

def node09_0457 : Tree := .fork row0455 node10_0457
theorem node09_0457_ok : replay ⟨292968,304687,292968,304687⟩ node09_0457 = true :=
  replay_fork (b := ⟨292968,304687,292968,304687⟩) row0455_ok node10_0457_ok

def node08_0457 : Tree := .fork node09_0454 node09_0457
theorem node08_0457_ok : replay ⟨292968,304687,281250,304687⟩ node08_0457 = true :=
  replay_fork (b := ⟨292968,304687,281250,304687⟩) node09_0454_ok node09_0457_ok

def node07_0457 : Tree := .fork node08_0450 node08_0457
theorem node07_0457_ok : replay ⟨281250,304687,281250,304687⟩ node07_0457 = true :=
  replay_fork (b := ⟨281250,304687,281250,304687⟩) node08_0450_ok node08_0457_ok

def node11_0459 : Tree := .fork row0458 row0459
theorem node11_0459_ok : replay ⟨304687,310546,281250,292968⟩ node11_0459 = true :=
  replay_fork (b := ⟨304687,310546,281250,292968⟩) row0458_ok row0459_ok

def node11_0461 : Tree := .fork row0460 row0461
theorem node11_0461_ok : replay ⟨310546,316406,281250,292968⟩ node11_0461 = true :=
  replay_fork (b := ⟨310546,316406,281250,292968⟩) row0460_ok row0461_ok

def node10_0461 : Tree := .fork node11_0459 node11_0461
theorem node10_0461_ok : replay ⟨304687,316406,281250,292968⟩ node10_0461 = true :=
  replay_fork (b := ⟨304687,316406,281250,292968⟩) node11_0459_ok node11_0461_ok

def node11_0463 : Tree := .fork row0462 row0463
theorem node11_0463_ok : replay ⟨304687,310546,292968,304687⟩ node11_0463 = true :=
  replay_fork (b := ⟨304687,310546,292968,304687⟩) row0462_ok row0463_ok

def node11_0465 : Tree := .fork row0464 row0465
theorem node11_0465_ok : replay ⟨310546,316406,292968,304687⟩ node11_0465 = true :=
  replay_fork (b := ⟨310546,316406,292968,304687⟩) row0464_ok row0465_ok

def node10_0465 : Tree := .fork node11_0463 node11_0465
theorem node10_0465_ok : replay ⟨304687,316406,292968,304687⟩ node10_0465 = true :=
  replay_fork (b := ⟨304687,316406,292968,304687⟩) node11_0463_ok node11_0465_ok

def node09_0465 : Tree := .fork node10_0461 node10_0465
theorem node09_0465_ok : replay ⟨304687,316406,281250,304687⟩ node09_0465 = true :=
  replay_fork (b := ⟨304687,316406,281250,304687⟩) node10_0461_ok node10_0465_ok

def node11_0467 : Tree := .fork row0466 row0467
theorem node11_0467_ok : replay ⟨316406,322265,281250,292968⟩ node11_0467 = true :=
  replay_fork (b := ⟨316406,322265,281250,292968⟩) row0466_ok row0467_ok

def node11_0469 : Tree := .fork row0468 row0469
theorem node11_0469_ok : replay ⟨322265,328125,281250,292968⟩ node11_0469 = true :=
  replay_fork (b := ⟨322265,328125,281250,292968⟩) row0468_ok row0469_ok

def node10_0469 : Tree := .fork node11_0467 node11_0469
theorem node10_0469_ok : replay ⟨316406,328125,281250,292968⟩ node10_0469 = true :=
  replay_fork (b := ⟨316406,328125,281250,292968⟩) node11_0467_ok node11_0469_ok

def node11_0471 : Tree := .fork row0470 row0471
theorem node11_0471_ok : replay ⟨316406,322265,292968,304687⟩ node11_0471 = true :=
  replay_fork (b := ⟨316406,322265,292968,304687⟩) row0470_ok row0471_ok

def node11_0473 : Tree := .fork row0472 row0473
theorem node11_0473_ok : replay ⟨322265,328125,292968,304687⟩ node11_0473 = true :=
  replay_fork (b := ⟨322265,328125,292968,304687⟩) row0472_ok row0473_ok

def node10_0473 : Tree := .fork node11_0471 node11_0473
theorem node10_0473_ok : replay ⟨316406,328125,292968,304687⟩ node10_0473 = true :=
  replay_fork (b := ⟨316406,328125,292968,304687⟩) node11_0471_ok node11_0473_ok

def node09_0473 : Tree := .fork node10_0469 node10_0473
theorem node09_0473_ok : replay ⟨316406,328125,281250,304687⟩ node09_0473 = true :=
  replay_fork (b := ⟨316406,328125,281250,304687⟩) node10_0469_ok node10_0473_ok

def node08_0473 : Tree := .fork node09_0465 node09_0473
theorem node08_0473_ok : replay ⟨304687,328125,281250,304687⟩ node08_0473 = true :=
  replay_fork (b := ⟨304687,328125,281250,304687⟩) node09_0465_ok node09_0473_ok

def node10_0476 : Tree := .fork row0475 row0476
theorem node10_0476_ok : replay ⟨310546,316406,304687,316406⟩ node10_0476 = true :=
  replay_fork (b := ⟨310546,316406,304687,316406⟩) row0475_ok row0476_ok

def node09_0476 : Tree := .fork row0474 node10_0476
theorem node09_0476_ok : replay ⟨304687,316406,304687,316406⟩ node09_0476 = true :=
  replay_fork (b := ⟨304687,316406,304687,316406⟩) row0474_ok node10_0476_ok

def node11_0478 : Tree := .fork row0477 row0478
theorem node11_0478_ok : replay ⟨316406,322265,304687,316406⟩ node11_0478 = true :=
  replay_fork (b := ⟨316406,322265,304687,316406⟩) row0477_ok row0478_ok

def node11_0480 : Tree := .fork row0479 row0480
theorem node11_0480_ok : replay ⟨322265,328125,304687,316406⟩ node11_0480 = true :=
  replay_fork (b := ⟨322265,328125,304687,316406⟩) row0479_ok row0480_ok

def node10_0480 : Tree := .fork node11_0478 node11_0480
theorem node10_0480_ok : replay ⟨316406,328125,304687,316406⟩ node10_0480 = true :=
  replay_fork (b := ⟨316406,328125,304687,316406⟩) node11_0478_ok node11_0480_ok

def node11_0483 : Tree := .fork row0482 row0483
theorem node11_0483_ok : replay ⟨322265,328125,316406,328125⟩ node11_0483 = true :=
  replay_fork (b := ⟨322265,328125,316406,328125⟩) row0482_ok row0483_ok

def node10_0483 : Tree := .fork row0481 node11_0483
theorem node10_0483_ok : replay ⟨316406,328125,316406,328125⟩ node10_0483 = true :=
  replay_fork (b := ⟨316406,328125,316406,328125⟩) row0481_ok node11_0483_ok

def node09_0483 : Tree := .fork node10_0480 node10_0483
theorem node09_0483_ok : replay ⟨316406,328125,304687,328125⟩ node09_0483 = true :=
  replay_fork (b := ⟨316406,328125,304687,328125⟩) node10_0480_ok node10_0483_ok

def node08_0483 : Tree := .fork node09_0476 node09_0483
theorem node08_0483_ok : replay ⟨304687,328125,304687,328125⟩ node08_0483 = true :=
  replay_fork (b := ⟨304687,328125,304687,328125⟩) node09_0476_ok node09_0483_ok

def node07_0483 : Tree := .fork node08_0473 node08_0483
theorem node07_0483_ok : replay ⟨304687,328125,281250,328125⟩ node07_0483 = true :=
  replay_fork (b := ⟨304687,328125,281250,328125⟩) node08_0473_ok node08_0483_ok

def node06_0483 : Tree := .fork node07_0457 node07_0483
theorem node06_0483_ok : replay ⟨281250,328125,281250,328125⟩ node06_0483 = true :=
  replay_fork (b := ⟨281250,328125,281250,328125⟩) node07_0457_ok node07_0483_ok

def node12_0485 : Tree := .fork row0484 row0485
theorem node12_0485_ok : replay ⟨328125,333984,281250,292968⟩ node12_0485 = true :=
  replay_fork (b := ⟨328125,333984,281250,292968⟩) row0484_ok row0485_ok

def node12_0487 : Tree := .fork row0486 row0487
theorem node12_0487_ok : replay ⟨333984,339843,281250,292968⟩ node12_0487 = true :=
  replay_fork (b := ⟨333984,339843,281250,292968⟩) row0486_ok row0487_ok

def node11_0487 : Tree := .fork node12_0485 node12_0487
theorem node11_0487_ok : replay ⟨328125,339843,281250,292968⟩ node11_0487 = true :=
  replay_fork (b := ⟨328125,339843,281250,292968⟩) node12_0485_ok node12_0487_ok

def node12_0489 : Tree := .fork row0488 row0489
theorem node12_0489_ok : replay ⟨328125,339843,292968,298827⟩ node12_0489 = true :=
  replay_fork (b := ⟨328125,339843,292968,298827⟩) row0488_ok row0489_ok

def node12_0491 : Tree := .fork row0490 row0491
theorem node12_0491_ok : replay ⟨328125,339843,298827,304687⟩ node12_0491 = true :=
  replay_fork (b := ⟨328125,339843,298827,304687⟩) row0490_ok row0491_ok

def node11_0491 : Tree := .fork node12_0489 node12_0491
theorem node11_0491_ok : replay ⟨328125,339843,292968,304687⟩ node11_0491 = true :=
  replay_fork (b := ⟨328125,339843,292968,304687⟩) node12_0489_ok node12_0491_ok

def node10_0491 : Tree := .fork node11_0487 node11_0491
theorem node10_0491_ok : replay ⟨328125,339843,281250,304687⟩ node10_0491 = true :=
  replay_fork (b := ⟨328125,339843,281250,304687⟩) node11_0487_ok node11_0491_ok

def node12_0493 : Tree := .fork row0492 row0493
theorem node12_0493_ok : replay ⟨339843,345702,281250,292968⟩ node12_0493 = true :=
  replay_fork (b := ⟨339843,345702,281250,292968⟩) row0492_ok row0493_ok

def node12_0495 : Tree := .fork row0494 row0495
theorem node12_0495_ok : replay ⟨345702,351562,281250,292968⟩ node12_0495 = true :=
  replay_fork (b := ⟨345702,351562,281250,292968⟩) row0494_ok row0495_ok

def node11_0495 : Tree := .fork node12_0493 node12_0495
theorem node11_0495_ok : replay ⟨339843,351562,281250,292968⟩ node11_0495 = true :=
  replay_fork (b := ⟨339843,351562,281250,292968⟩) node12_0493_ok node12_0495_ok

def node12_0497 : Tree := .fork row0496 row0497
theorem node12_0497_ok : replay ⟨339843,345702,292968,304687⟩ node12_0497 = true :=
  replay_fork (b := ⟨339843,345702,292968,304687⟩) row0496_ok row0497_ok

def node12_0499 : Tree := .fork row0498 row0499
theorem node12_0499_ok : replay ⟨345702,351562,292968,304687⟩ node12_0499 = true :=
  replay_fork (b := ⟨345702,351562,292968,304687⟩) row0498_ok row0499_ok

def node11_0499 : Tree := .fork node12_0497 node12_0499
theorem node11_0499_ok : replay ⟨339843,351562,292968,304687⟩ node11_0499 = true :=
  replay_fork (b := ⟨339843,351562,292968,304687⟩) node12_0497_ok node12_0499_ok

def node10_0499 : Tree := .fork node11_0495 node11_0499
theorem node10_0499_ok : replay ⟨339843,351562,281250,304687⟩ node10_0499 = true :=
  replay_fork (b := ⟨339843,351562,281250,304687⟩) node11_0495_ok node11_0499_ok

def node09_0499 : Tree := .fork node10_0491 node10_0499
theorem node09_0499_ok : replay ⟨328125,351562,281250,304687⟩ node09_0499 = true :=
  replay_fork (b := ⟨328125,351562,281250,304687⟩) node10_0491_ok node10_0499_ok

def node12_0501 : Tree := .fork row0500 row0501
theorem node12_0501_ok : replay ⟨328125,339843,304687,310546⟩ node12_0501 = true :=
  replay_fork (b := ⟨328125,339843,304687,310546⟩) row0500_ok row0501_ok

def node12_0503 : Tree := .fork row0502 row0503
theorem node12_0503_ok : replay ⟨328125,339843,310546,316406⟩ node12_0503 = true :=
  replay_fork (b := ⟨328125,339843,310546,316406⟩) row0502_ok row0503_ok

def node11_0503 : Tree := .fork node12_0501 node12_0503
theorem node11_0503_ok : replay ⟨328125,339843,304687,316406⟩ node11_0503 = true :=
  replay_fork (b := ⟨328125,339843,304687,316406⟩) node12_0501_ok node12_0503_ok

def node12_0505 : Tree := .fork row0504 row0505
theorem node12_0505_ok : replay ⟨339843,345702,304687,316406⟩ node12_0505 = true :=
  replay_fork (b := ⟨339843,345702,304687,316406⟩) row0504_ok row0505_ok

def node12_0507 : Tree := .fork row0506 row0507
theorem node12_0507_ok : replay ⟨345702,351562,304687,316406⟩ node12_0507 = true :=
  replay_fork (b := ⟨345702,351562,304687,316406⟩) row0506_ok row0507_ok

def node11_0507 : Tree := .fork node12_0505 node12_0507
theorem node11_0507_ok : replay ⟨339843,351562,304687,316406⟩ node11_0507 = true :=
  replay_fork (b := ⟨339843,351562,304687,316406⟩) node12_0505_ok node12_0507_ok

def node10_0507 : Tree := .fork node11_0503 node11_0507
theorem node10_0507_ok : replay ⟨328125,351562,304687,316406⟩ node10_0507 = true :=
  replay_fork (b := ⟨328125,351562,304687,316406⟩) node11_0503_ok node11_0507_ok

def node12_0509 : Tree := .fork row0508 row0509
theorem node12_0509_ok : replay ⟨328125,339843,316406,322265⟩ node12_0509 = true :=
  replay_fork (b := ⟨328125,339843,316406,322265⟩) row0508_ok row0509_ok

def node12_0511 : Tree := .fork row0510 row0511
theorem node12_0511_ok : replay ⟨328125,339843,322265,328125⟩ node12_0511 = true :=
  replay_fork (b := ⟨328125,339843,322265,328125⟩) row0510_ok row0511_ok

def node11_0511 : Tree := .fork node12_0509 node12_0511
theorem node11_0511_ok : replay ⟨328125,339843,316406,328125⟩ node11_0511 = true :=
  replay_fork (b := ⟨328125,339843,316406,328125⟩) node12_0509_ok node12_0511_ok

def node12_0513 : Tree := .fork row0512 row0513
theorem node12_0513_ok : replay ⟨339843,345702,316406,328125⟩ node12_0513 = true :=
  replay_fork (b := ⟨339843,345702,316406,328125⟩) row0512_ok row0513_ok

def node12_0515 : Tree := .fork row0514 row0515
theorem node12_0515_ok : replay ⟨345702,351562,316406,328125⟩ node12_0515 = true :=
  replay_fork (b := ⟨345702,351562,316406,328125⟩) row0514_ok row0515_ok

def node11_0515 : Tree := .fork node12_0513 node12_0515
theorem node11_0515_ok : replay ⟨339843,351562,316406,328125⟩ node11_0515 = true :=
  replay_fork (b := ⟨339843,351562,316406,328125⟩) node12_0513_ok node12_0515_ok

def node10_0515 : Tree := .fork node11_0511 node11_0515
theorem node10_0515_ok : replay ⟨328125,351562,316406,328125⟩ node10_0515 = true :=
  replay_fork (b := ⟨328125,351562,316406,328125⟩) node11_0511_ok node11_0515_ok

def node09_0515 : Tree := .fork node10_0507 node10_0515
theorem node09_0515_ok : replay ⟨328125,351562,304687,328125⟩ node09_0515 = true :=
  replay_fork (b := ⟨328125,351562,304687,328125⟩) node10_0507_ok node10_0515_ok

def node08_0515 : Tree := .fork node09_0499 node09_0515
theorem node08_0515_ok : replay ⟨328125,351562,281250,328125⟩ node08_0515 = true :=
  replay_fork (b := ⟨328125,351562,281250,328125⟩) node09_0499_ok node09_0515_ok

def node12_0518 : Tree := .fork row0517 row0518
theorem node12_0518_ok : replay ⟨351562,357421,292968,304687⟩ node12_0518 = true :=
  replay_fork (b := ⟨351562,357421,292968,304687⟩) row0517_ok row0518_ok

def node12_0520 : Tree := .fork row0519 row0520
theorem node12_0520_ok : replay ⟨357421,363281,292968,304687⟩ node12_0520 = true :=
  replay_fork (b := ⟨357421,363281,292968,304687⟩) row0519_ok row0520_ok

def node11_0520 : Tree := .fork node12_0518 node12_0520
theorem node11_0520_ok : replay ⟨351562,363281,292968,304687⟩ node11_0520 = true :=
  replay_fork (b := ⟨351562,363281,292968,304687⟩) node12_0518_ok node12_0520_ok

def node10_0520 : Tree := .fork row0516 node11_0520
theorem node10_0520_ok : replay ⟨351562,363281,281250,304687⟩ node10_0520 = true :=
  replay_fork (b := ⟨351562,363281,281250,304687⟩) row0516_ok node11_0520_ok

def node09_0521 : Tree := .fork node10_0520 row0521
theorem node09_0521_ok : replay ⟨351562,375000,281250,304687⟩ node09_0521 = true :=
  replay_fork (b := ⟨351562,375000,281250,304687⟩) node10_0520_ok row0521_ok

def node12_0523 : Tree := .fork row0522 row0523
theorem node12_0523_ok : replay ⟨351562,357421,304687,316406⟩ node12_0523 = true :=
  replay_fork (b := ⟨351562,357421,304687,316406⟩) row0522_ok row0523_ok

def node12_0525 : Tree := .fork row0524 row0525
theorem node12_0525_ok : replay ⟨357421,363281,304687,316406⟩ node12_0525 = true :=
  replay_fork (b := ⟨357421,363281,304687,316406⟩) row0524_ok row0525_ok

def node11_0525 : Tree := .fork node12_0523 node12_0525
theorem node11_0525_ok : replay ⟨351562,363281,304687,316406⟩ node11_0525 = true :=
  replay_fork (b := ⟨351562,363281,304687,316406⟩) node12_0523_ok node12_0525_ok

def node12_0527 : Tree := .fork row0526 row0527
theorem node12_0527_ok : replay ⟨351562,357421,316406,328125⟩ node12_0527 = true :=
  replay_fork (b := ⟨351562,357421,316406,328125⟩) row0526_ok row0527_ok

def node12_0529 : Tree := .fork row0528 row0529
theorem node12_0529_ok : replay ⟨357421,363281,316406,328125⟩ node12_0529 = true :=
  replay_fork (b := ⟨357421,363281,316406,328125⟩) row0528_ok row0529_ok

def node11_0529 : Tree := .fork node12_0527 node12_0529
theorem node11_0529_ok : replay ⟨351562,363281,316406,328125⟩ node11_0529 = true :=
  replay_fork (b := ⟨351562,363281,316406,328125⟩) node12_0527_ok node12_0529_ok

def node10_0529 : Tree := .fork node11_0525 node11_0529
theorem node10_0529_ok : replay ⟨351562,363281,304687,328125⟩ node10_0529 = true :=
  replay_fork (b := ⟨351562,363281,304687,328125⟩) node11_0525_ok node11_0529_ok

def node14_0532 : Tree := .fork row0531 row0532
theorem node14_0532_ok : replay ⟨366210,369140,304687,310546⟩ node14_0532 = true :=
  replay_fork (b := ⟨366210,369140,304687,310546⟩) row0531_ok row0532_ok

def node13_0532 : Tree := .fork row0530 node14_0532
theorem node13_0532_ok : replay ⟨363281,369140,304687,310546⟩ node13_0532 = true :=
  replay_fork (b := ⟨363281,369140,304687,310546⟩) row0530_ok node14_0532_ok

def node12_0533 : Tree := .fork node13_0532 row0533
theorem node12_0533_ok : replay ⟨363281,369140,304687,316406⟩ node12_0533 = true :=
  replay_fork (b := ⟨363281,369140,304687,316406⟩) node13_0532_ok row0533_ok

def node14_0536 : Tree := .fork row0535 row0536
theorem node14_0536_ok : replay ⟨369140,372070,310546,316406⟩ node14_0536 = true :=
  replay_fork (b := ⟨369140,372070,310546,316406⟩) row0535_ok row0536_ok

def node14_0538 : Tree := .fork row0537 row0538
theorem node14_0538_ok : replay ⟨372070,375000,310546,316406⟩ node14_0538 = true :=
  replay_fork (b := ⟨372070,375000,310546,316406⟩) row0537_ok row0538_ok

def node13_0538 : Tree := .fork node14_0536 node14_0538
theorem node13_0538_ok : replay ⟨369140,375000,310546,316406⟩ node13_0538 = true :=
  replay_fork (b := ⟨369140,375000,310546,316406⟩) node14_0536_ok node14_0538_ok

def node12_0538 : Tree := .fork row0534 node13_0538
theorem node12_0538_ok : replay ⟨369140,375000,304687,316406⟩ node12_0538 = true :=
  replay_fork (b := ⟨369140,375000,304687,316406⟩) row0534_ok node13_0538_ok

def node11_0538 : Tree := .fork node12_0533 node12_0538
theorem node11_0538_ok : replay ⟨363281,375000,304687,316406⟩ node11_0538 = true :=
  replay_fork (b := ⟨363281,375000,304687,316406⟩) node12_0533_ok node12_0538_ok

def node12_0540 : Tree := .fork row0539 row0540
theorem node12_0540_ok : replay ⟨363281,369140,316406,328125⟩ node12_0540 = true :=
  replay_fork (b := ⟨363281,369140,316406,328125⟩) row0539_ok row0540_ok

def node12_0542 : Tree := .fork row0541 row0542
theorem node12_0542_ok : replay ⟨369140,375000,316406,328125⟩ node12_0542 = true :=
  replay_fork (b := ⟨369140,375000,316406,328125⟩) row0541_ok row0542_ok

def node11_0542 : Tree := .fork node12_0540 node12_0542
theorem node11_0542_ok : replay ⟨363281,375000,316406,328125⟩ node11_0542 = true :=
  replay_fork (b := ⟨363281,375000,316406,328125⟩) node12_0540_ok node12_0542_ok

def node10_0542 : Tree := .fork node11_0538 node11_0542
theorem node10_0542_ok : replay ⟨363281,375000,304687,328125⟩ node10_0542 = true :=
  replay_fork (b := ⟨363281,375000,304687,328125⟩) node11_0538_ok node11_0542_ok

def node09_0542 : Tree := .fork node10_0529 node10_0542
theorem node09_0542_ok : replay ⟨351562,375000,304687,328125⟩ node09_0542 = true :=
  replay_fork (b := ⟨351562,375000,304687,328125⟩) node10_0529_ok node10_0542_ok

def node08_0542 : Tree := .fork node09_0521 node09_0542
theorem node08_0542_ok : replay ⟨351562,375000,281250,328125⟩ node08_0542 = true :=
  replay_fork (b := ⟨351562,375000,281250,328125⟩) node09_0521_ok node09_0542_ok

def node07_0542 : Tree := .fork node08_0515 node08_0542
theorem node07_0542_ok : replay ⟨328125,375000,281250,328125⟩ node07_0542 = true :=
  replay_fork (b := ⟨328125,375000,281250,328125⟩) node08_0515_ok node08_0542_ok

def node10_0545 : Tree := .fork row0544 row0545
theorem node10_0545_ok : replay ⟨333984,339843,328125,339843⟩ node10_0545 = true :=
  replay_fork (b := ⟨333984,339843,328125,339843⟩) row0544_ok row0545_ok

def node09_0545 : Tree := .fork row0543 node10_0545
theorem node09_0545_ok : replay ⟨328125,339843,328125,339843⟩ node09_0545 = true :=
  replay_fork (b := ⟨328125,339843,328125,339843⟩) row0543_ok node10_0545_ok

def node11_0547 : Tree := .fork row0546 row0547
theorem node11_0547_ok : replay ⟨339843,345702,328125,339843⟩ node11_0547 = true :=
  replay_fork (b := ⟨339843,345702,328125,339843⟩) row0546_ok row0547_ok

def node11_0549 : Tree := .fork row0548 row0549
theorem node11_0549_ok : replay ⟨345702,351562,328125,339843⟩ node11_0549 = true :=
  replay_fork (b := ⟨345702,351562,328125,339843⟩) row0548_ok row0549_ok

def node10_0549 : Tree := .fork node11_0547 node11_0549
theorem node10_0549_ok : replay ⟨339843,351562,328125,339843⟩ node10_0549 = true :=
  replay_fork (b := ⟨339843,351562,328125,339843⟩) node11_0547_ok node11_0549_ok

def node11_0552 : Tree := .fork row0551 row0552
theorem node11_0552_ok : replay ⟨345702,351562,339843,351562⟩ node11_0552 = true :=
  replay_fork (b := ⟨345702,351562,339843,351562⟩) row0551_ok row0552_ok

def node10_0552 : Tree := .fork row0550 node11_0552
theorem node10_0552_ok : replay ⟨339843,351562,339843,351562⟩ node10_0552 = true :=
  replay_fork (b := ⟨339843,351562,339843,351562⟩) row0550_ok node11_0552_ok

def node09_0552 : Tree := .fork node10_0549 node10_0552
theorem node09_0552_ok : replay ⟨339843,351562,328125,351562⟩ node09_0552 = true :=
  replay_fork (b := ⟨339843,351562,328125,351562⟩) node10_0549_ok node10_0552_ok

def node08_0552 : Tree := .fork node09_0545 node09_0552
theorem node08_0552_ok : replay ⟨328125,351562,328125,351562⟩ node08_0552 = true :=
  replay_fork (b := ⟨328125,351562,328125,351562⟩) node09_0545_ok node09_0552_ok

def node12_0554 : Tree := .fork row0553 row0554
theorem node12_0554_ok : replay ⟨351562,357421,328125,339843⟩ node12_0554 = true :=
  replay_fork (b := ⟨351562,357421,328125,339843⟩) row0553_ok row0554_ok

def node12_0556 : Tree := .fork row0555 row0556
theorem node12_0556_ok : replay ⟨357421,363281,328125,339843⟩ node12_0556 = true :=
  replay_fork (b := ⟨357421,363281,328125,339843⟩) row0555_ok row0556_ok

def node11_0556 : Tree := .fork node12_0554 node12_0556
theorem node11_0556_ok : replay ⟨351562,363281,328125,339843⟩ node11_0556 = true :=
  replay_fork (b := ⟨351562,363281,328125,339843⟩) node12_0554_ok node12_0556_ok

def node12_0558 : Tree := .fork row0557 row0558
theorem node12_0558_ok : replay ⟨351562,357421,339843,351562⟩ node12_0558 = true :=
  replay_fork (b := ⟨351562,357421,339843,351562⟩) row0557_ok row0558_ok

def node12_0560 : Tree := .fork row0559 row0560
theorem node12_0560_ok : replay ⟨357421,363281,339843,351562⟩ node12_0560 = true :=
  replay_fork (b := ⟨357421,363281,339843,351562⟩) row0559_ok row0560_ok

def node11_0560 : Tree := .fork node12_0558 node12_0560
theorem node11_0560_ok : replay ⟨351562,363281,339843,351562⟩ node11_0560 = true :=
  replay_fork (b := ⟨351562,363281,339843,351562⟩) node12_0558_ok node12_0560_ok

def node10_0560 : Tree := .fork node11_0556 node11_0560
theorem node10_0560_ok : replay ⟨351562,363281,328125,351562⟩ node10_0560 = true :=
  replay_fork (b := ⟨351562,363281,328125,351562⟩) node11_0556_ok node11_0560_ok

def node12_0562 : Tree := .fork row0561 row0562
theorem node12_0562_ok : replay ⟨363281,369140,328125,339843⟩ node12_0562 = true :=
  replay_fork (b := ⟨363281,369140,328125,339843⟩) row0561_ok row0562_ok

def node12_0564 : Tree := .fork row0563 row0564
theorem node12_0564_ok : replay ⟨369140,375000,328125,339843⟩ node12_0564 = true :=
  replay_fork (b := ⟨369140,375000,328125,339843⟩) row0563_ok row0564_ok

def node11_0564 : Tree := .fork node12_0562 node12_0564
theorem node11_0564_ok : replay ⟨363281,375000,328125,339843⟩ node11_0564 = true :=
  replay_fork (b := ⟨363281,375000,328125,339843⟩) node12_0562_ok node12_0564_ok

def node12_0566 : Tree := .fork row0565 row0566
theorem node12_0566_ok : replay ⟨363281,369140,339843,351562⟩ node12_0566 = true :=
  replay_fork (b := ⟨363281,369140,339843,351562⟩) row0565_ok row0566_ok

def node12_0568 : Tree := .fork row0567 row0568
theorem node12_0568_ok : replay ⟨369140,375000,339843,351562⟩ node12_0568 = true :=
  replay_fork (b := ⟨369140,375000,339843,351562⟩) row0567_ok row0568_ok

def node11_0568 : Tree := .fork node12_0566 node12_0568
theorem node11_0568_ok : replay ⟨363281,375000,339843,351562⟩ node11_0568 = true :=
  replay_fork (b := ⟨363281,375000,339843,351562⟩) node12_0566_ok node12_0568_ok

def node10_0568 : Tree := .fork node11_0564 node11_0568
theorem node10_0568_ok : replay ⟨363281,375000,328125,351562⟩ node10_0568 = true :=
  replay_fork (b := ⟨363281,375000,328125,351562⟩) node11_0564_ok node11_0568_ok

def node09_0568 : Tree := .fork node10_0560 node10_0568
theorem node09_0568_ok : replay ⟨351562,375000,328125,351562⟩ node09_0568 = true :=
  replay_fork (b := ⟨351562,375000,328125,351562⟩) node10_0560_ok node10_0568_ok

def node11_0571 : Tree := .fork row0570 row0571
theorem node11_0571_ok : replay ⟨357421,363281,351562,363281⟩ node11_0571 = true :=
  replay_fork (b := ⟨357421,363281,351562,363281⟩) row0570_ok row0571_ok

def node10_0571 : Tree := .fork row0569 node11_0571
theorem node10_0571_ok : replay ⟨351562,363281,351562,363281⟩ node10_0571 = true :=
  replay_fork (b := ⟨351562,363281,351562,363281⟩) row0569_ok node11_0571_ok

def node12_0573 : Tree := .fork row0572 row0573
theorem node12_0573_ok : replay ⟨363281,369140,351562,363281⟩ node12_0573 = true :=
  replay_fork (b := ⟨363281,369140,351562,363281⟩) row0572_ok row0573_ok

def node12_0575 : Tree := .fork row0574 row0575
theorem node12_0575_ok : replay ⟨369140,375000,351562,363281⟩ node12_0575 = true :=
  replay_fork (b := ⟨369140,375000,351562,363281⟩) row0574_ok row0575_ok

def node11_0575 : Tree := .fork node12_0573 node12_0575
theorem node11_0575_ok : replay ⟨363281,375000,351562,363281⟩ node11_0575 = true :=
  replay_fork (b := ⟨363281,375000,351562,363281⟩) node12_0573_ok node12_0575_ok

def node12_0578 : Tree := .fork row0577 row0578
theorem node12_0578_ok : replay ⟨369140,375000,363281,375000⟩ node12_0578 = true :=
  replay_fork (b := ⟨369140,375000,363281,375000⟩) row0577_ok row0578_ok

def node11_0578 : Tree := .fork row0576 node12_0578
theorem node11_0578_ok : replay ⟨363281,375000,363281,375000⟩ node11_0578 = true :=
  replay_fork (b := ⟨363281,375000,363281,375000⟩) row0576_ok node12_0578_ok

def node10_0578 : Tree := .fork node11_0575 node11_0578
theorem node10_0578_ok : replay ⟨363281,375000,351562,375000⟩ node10_0578 = true :=
  replay_fork (b := ⟨363281,375000,351562,375000⟩) node11_0575_ok node11_0578_ok

def node09_0578 : Tree := .fork node10_0571 node10_0578
theorem node09_0578_ok : replay ⟨351562,375000,351562,375000⟩ node09_0578 = true :=
  replay_fork (b := ⟨351562,375000,351562,375000⟩) node10_0571_ok node10_0578_ok

def node08_0578 : Tree := .fork node09_0568 node09_0578
theorem node08_0578_ok : replay ⟨351562,375000,328125,375000⟩ node08_0578 = true :=
  replay_fork (b := ⟨351562,375000,328125,375000⟩) node09_0568_ok node09_0578_ok

def node07_0578 : Tree := .fork node08_0552 node08_0578
theorem node07_0578_ok : replay ⟨328125,375000,328125,375000⟩ node07_0578 = true :=
  replay_fork (b := ⟨328125,375000,328125,375000⟩) node08_0552_ok node08_0578_ok

def node06_0578 : Tree := .fork node07_0542 node07_0578
theorem node06_0578_ok : replay ⟨328125,375000,281250,375000⟩ node06_0578 = true :=
  replay_fork (b := ⟨328125,375000,281250,375000⟩) node07_0542_ok node07_0578_ok

def node05_0578 : Tree := .fork node06_0483 node06_0578
theorem node05_0578_ok : replay ⟨281250,375000,281250,375000⟩ node05_0578 = true :=
  replay_fork (b := ⟨281250,375000,281250,375000⟩) node06_0483_ok node06_0578_ok

def node04_0578 : Tree := .fork node05_0447 node05_0578
theorem node04_0578_ok : replay ⟨281250,375000,187500,375000⟩ node04_0578 = true :=
  replay_fork (b := ⟨281250,375000,187500,375000⟩) node05_0447_ok node05_0578_ok

def node03_0578 : Tree := .fork node04_0371 node04_0578
theorem node03_0578_ok : replay ⟨187500,375000,187500,375000⟩ node03_0578 = true :=
  replay_fork (b := ⟨187500,375000,187500,375000⟩) node04_0371_ok node04_0578_ok

def node02_0578 : Tree := .fork node03_0166 node03_0578
theorem node02_0578_ok : replay ⟨187500,375000,0,375000⟩ node02_0578 = true :=
  replay_fork (b := ⟨187500,375000,0,375000⟩) node03_0166_ok node03_0578_ok

def node01_0578 : Tree := .fork node02_0115 node02_0578
theorem node01_0578_ok : replay ⟨0,375000,0,375000⟩ node01_0578 = true :=
  replay_fork (b := ⟨0,375000,0,375000⟩) node02_0115_ok node02_0578_ok

def node11_0583 : Tree := .fork row0582 row0583
theorem node11_0583_ok : replay ⟨375000,398437,304687,316406⟩ node11_0583 = true :=
  replay_fork (b := ⟨375000,398437,304687,316406⟩) row0582_ok row0583_ok

def node15_0586 : Tree := .fork row0585 row0586
theorem node15_0586_ok : replay ⟨377929,380859,316406,322265⟩ node15_0586 = true :=
  replay_fork (b := ⟨377929,380859,316406,322265⟩) row0585_ok row0586_ok

def node14_0586 : Tree := .fork row0584 node15_0586
theorem node14_0586_ok : replay ⟨375000,380859,316406,322265⟩ node14_0586 = true :=
  replay_fork (b := ⟨375000,380859,316406,322265⟩) row0584_ok node15_0586_ok

def node13_0587 : Tree := .fork node14_0586 row0587
theorem node13_0587_ok : replay ⟨375000,386718,316406,322265⟩ node13_0587 = true :=
  replay_fork (b := ⟨375000,386718,316406,322265⟩) node14_0586_ok row0587_ok

def node13_0589 : Tree := .fork row0588 row0589
theorem node13_0589_ok : replay ⟨375000,386718,322265,328125⟩ node13_0589 = true :=
  replay_fork (b := ⟨375000,386718,322265,328125⟩) row0588_ok row0589_ok

def node12_0589 : Tree := .fork node13_0587 node13_0589
theorem node12_0589_ok : replay ⟨375000,386718,316406,328125⟩ node12_0589 = true :=
  replay_fork (b := ⟨375000,386718,316406,328125⟩) node13_0587_ok node13_0589_ok

def node11_0590 : Tree := .fork node12_0589 row0590
theorem node11_0590_ok : replay ⟨375000,398437,316406,328125⟩ node11_0590 = true :=
  replay_fork (b := ⟨375000,398437,316406,328125⟩) node12_0589_ok row0590_ok

def node10_0590 : Tree := .fork node11_0583 node11_0590
theorem node10_0590_ok : replay ⟨375000,398437,304687,328125⟩ node10_0590 = true :=
  replay_fork (b := ⟨375000,398437,304687,328125⟩) node11_0583_ok node11_0590_ok

def node09_0590 : Tree := .fork row0581 node10_0590
theorem node09_0590_ok : replay ⟨375000,398437,281250,328125⟩ node09_0590 = true :=
  replay_fork (b := ⟨375000,398437,281250,328125⟩) row0581_ok node10_0590_ok

def node08_0591 : Tree := .fork node09_0590 row0591
theorem node08_0591_ok : replay ⟨375000,421875,281250,328125⟩ node08_0591 = true :=
  replay_fork (b := ⟨375000,421875,281250,328125⟩) node09_0590_ok row0591_ok

def node13_0593 : Tree := .fork row0592 row0593
theorem node13_0593_ok : replay ⟨375000,380859,328125,339843⟩ node13_0593 = true :=
  replay_fork (b := ⟨375000,380859,328125,339843⟩) row0592_ok row0593_ok

def node13_0595 : Tree := .fork row0594 row0595
theorem node13_0595_ok : replay ⟨380859,386718,328125,339843⟩ node13_0595 = true :=
  replay_fork (b := ⟨380859,386718,328125,339843⟩) row0594_ok row0595_ok

def node12_0595 : Tree := .fork node13_0593 node13_0595
theorem node12_0595_ok : replay ⟨375000,386718,328125,339843⟩ node12_0595 = true :=
  replay_fork (b := ⟨375000,386718,328125,339843⟩) node13_0593_ok node13_0595_ok

def node13_0597 : Tree := .fork row0596 row0597
theorem node13_0597_ok : replay ⟨375000,386718,339843,345702⟩ node13_0597 = true :=
  replay_fork (b := ⟨375000,386718,339843,345702⟩) row0596_ok row0597_ok

def node13_0599 : Tree := .fork row0598 row0599
theorem node13_0599_ok : replay ⟨375000,386718,345702,351562⟩ node13_0599 = true :=
  replay_fork (b := ⟨375000,386718,345702,351562⟩) row0598_ok row0599_ok

def node12_0599 : Tree := .fork node13_0597 node13_0599
theorem node12_0599_ok : replay ⟨375000,386718,339843,351562⟩ node12_0599 = true :=
  replay_fork (b := ⟨375000,386718,339843,351562⟩) node13_0597_ok node13_0599_ok

def node11_0599 : Tree := .fork node12_0595 node12_0599
theorem node11_0599_ok : replay ⟨375000,386718,328125,351562⟩ node11_0599 = true :=
  replay_fork (b := ⟨375000,386718,328125,351562⟩) node12_0595_ok node12_0599_ok

def node16_0603 : Tree := .fork row0602 row0603
theorem node16_0603_ok : replay ⟨389647,392577,331054,333984⟩ node16_0603 = true :=
  replay_fork (b := ⟨389647,392577,331054,333984⟩) row0602_ok row0603_ok

def node15_0603 : Tree := .fork row0601 node16_0603
theorem node15_0603_ok : replay ⟨389647,392577,328125,333984⟩ node15_0603 = true :=
  replay_fork (b := ⟨389647,392577,328125,333984⟩) row0601_ok node16_0603_ok

def node14_0603 : Tree := .fork row0600 node15_0603
theorem node14_0603_ok : replay ⟨386718,392577,328125,333984⟩ node14_0603 = true :=
  replay_fork (b := ⟨386718,392577,328125,333984⟩) row0600_ok node15_0603_ok

def node13_0604 : Tree := .fork node14_0603 row0604
theorem node13_0604_ok : replay ⟨386718,392577,328125,339843⟩ node13_0604 = true :=
  replay_fork (b := ⟨386718,392577,328125,339843⟩) node14_0603_ok row0604_ok

def node14_0607 : Tree := .fork row0606 row0607
theorem node14_0607_ok : replay ⟨392577,398437,333984,339843⟩ node14_0607 = true :=
  replay_fork (b := ⟨392577,398437,333984,339843⟩) row0606_ok row0607_ok

def node13_0607 : Tree := .fork row0605 node14_0607
theorem node13_0607_ok : replay ⟨392577,398437,328125,339843⟩ node13_0607 = true :=
  replay_fork (b := ⟨392577,398437,328125,339843⟩) row0605_ok node14_0607_ok

def node12_0607 : Tree := .fork node13_0604 node13_0607
theorem node12_0607_ok : replay ⟨386718,398437,328125,339843⟩ node12_0607 = true :=
  replay_fork (b := ⟨386718,398437,328125,339843⟩) node13_0604_ok node13_0607_ok

def node13_0609 : Tree := .fork row0608 row0609
theorem node13_0609_ok : replay ⟨386718,392577,339843,351562⟩ node13_0609 = true :=
  replay_fork (b := ⟨386718,392577,339843,351562⟩) row0608_ok row0609_ok

def node13_0611 : Tree := .fork row0610 row0611
theorem node13_0611_ok : replay ⟨392577,398437,339843,351562⟩ node13_0611 = true :=
  replay_fork (b := ⟨392577,398437,339843,351562⟩) row0610_ok row0611_ok

def node12_0611 : Tree := .fork node13_0609 node13_0611
theorem node12_0611_ok : replay ⟨386718,398437,339843,351562⟩ node12_0611 = true :=
  replay_fork (b := ⟨386718,398437,339843,351562⟩) node13_0609_ok node13_0611_ok

def node11_0611 : Tree := .fork node12_0607 node12_0611
theorem node11_0611_ok : replay ⟨386718,398437,328125,351562⟩ node11_0611 = true :=
  replay_fork (b := ⟨386718,398437,328125,351562⟩) node12_0607_ok node12_0611_ok

def node10_0611 : Tree := .fork node11_0599 node11_0611
theorem node10_0611_ok : replay ⟨375000,398437,328125,351562⟩ node10_0611 = true :=
  replay_fork (b := ⟨375000,398437,328125,351562⟩) node11_0599_ok node11_0611_ok

def node13_0613 : Tree := .fork row0612 row0613
theorem node13_0613_ok : replay ⟨375000,386718,351562,357421⟩ node13_0613 = true :=
  replay_fork (b := ⟨375000,386718,351562,357421⟩) row0612_ok row0613_ok

def node13_0615 : Tree := .fork row0614 row0615
theorem node13_0615_ok : replay ⟨375000,386718,357421,363281⟩ node13_0615 = true :=
  replay_fork (b := ⟨375000,386718,357421,363281⟩) row0614_ok row0615_ok

def node12_0615 : Tree := .fork node13_0613 node13_0615
theorem node12_0615_ok : replay ⟨375000,386718,351562,363281⟩ node12_0615 = true :=
  replay_fork (b := ⟨375000,386718,351562,363281⟩) node13_0613_ok node13_0615_ok

def node13_0617 : Tree := .fork row0616 row0617
theorem node13_0617_ok : replay ⟨386718,392577,351562,363281⟩ node13_0617 = true :=
  replay_fork (b := ⟨386718,392577,351562,363281⟩) row0616_ok row0617_ok

def node13_0619 : Tree := .fork row0618 row0619
theorem node13_0619_ok : replay ⟨392577,398437,351562,363281⟩ node13_0619 = true :=
  replay_fork (b := ⟨392577,398437,351562,363281⟩) row0618_ok row0619_ok

def node12_0619 : Tree := .fork node13_0617 node13_0619
theorem node12_0619_ok : replay ⟨386718,398437,351562,363281⟩ node12_0619 = true :=
  replay_fork (b := ⟨386718,398437,351562,363281⟩) node13_0617_ok node13_0619_ok

def node11_0619 : Tree := .fork node12_0615 node12_0619
theorem node11_0619_ok : replay ⟨375000,398437,351562,363281⟩ node11_0619 = true :=
  replay_fork (b := ⟨375000,398437,351562,363281⟩) node12_0615_ok node12_0619_ok

def node13_0621 : Tree := .fork row0620 row0621
theorem node13_0621_ok : replay ⟨375000,386718,363281,369140⟩ node13_0621 = true :=
  replay_fork (b := ⟨375000,386718,363281,369140⟩) row0620_ok row0621_ok

def node13_0623 : Tree := .fork row0622 row0623
theorem node13_0623_ok : replay ⟨375000,386718,369140,375000⟩ node13_0623 = true :=
  replay_fork (b := ⟨375000,386718,369140,375000⟩) row0622_ok row0623_ok

def node12_0623 : Tree := .fork node13_0621 node13_0623
theorem node12_0623_ok : replay ⟨375000,386718,363281,375000⟩ node12_0623 = true :=
  replay_fork (b := ⟨375000,386718,363281,375000⟩) node13_0621_ok node13_0623_ok

def node13_0625 : Tree := .fork row0624 row0625
theorem node13_0625_ok : replay ⟨386718,392577,363281,375000⟩ node13_0625 = true :=
  replay_fork (b := ⟨386718,392577,363281,375000⟩) row0624_ok row0625_ok

def node13_0627 : Tree := .fork row0626 row0627
theorem node13_0627_ok : replay ⟨392577,398437,363281,375000⟩ node13_0627 = true :=
  replay_fork (b := ⟨392577,398437,363281,375000⟩) row0626_ok row0627_ok

def node12_0627 : Tree := .fork node13_0625 node13_0627
theorem node12_0627_ok : replay ⟨386718,398437,363281,375000⟩ node12_0627 = true :=
  replay_fork (b := ⟨386718,398437,363281,375000⟩) node13_0625_ok node13_0627_ok

def node11_0627 : Tree := .fork node12_0623 node12_0627
theorem node11_0627_ok : replay ⟨375000,398437,363281,375000⟩ node11_0627 = true :=
  replay_fork (b := ⟨375000,398437,363281,375000⟩) node12_0623_ok node12_0627_ok

def node10_0627 : Tree := .fork node11_0619 node11_0627
theorem node10_0627_ok : replay ⟨375000,398437,351562,375000⟩ node10_0627 = true :=
  replay_fork (b := ⟨375000,398437,351562,375000⟩) node11_0619_ok node11_0627_ok

def node09_0627 : Tree := .fork node10_0611 node10_0627
theorem node09_0627_ok : replay ⟨375000,398437,328125,375000⟩ node09_0627 = true :=
  replay_fork (b := ⟨375000,398437,328125,375000⟩) node10_0611_ok node10_0627_ok

def node14_0630 : Tree := .fork row0629 row0630
theorem node14_0630_ok : replay ⟨398437,404296,339843,345702⟩ node14_0630 = true :=
  replay_fork (b := ⟨398437,404296,339843,345702⟩) row0629_ok row0630_ok

def node13_0631 : Tree := .fork node14_0630 row0631
theorem node13_0631_ok : replay ⟨398437,404296,339843,351562⟩ node13_0631 = true :=
  replay_fork (b := ⟨398437,404296,339843,351562⟩) node14_0630_ok row0631_ok

def node14_0634 : Tree := .fork row0633 row0634
theorem node14_0634_ok : replay ⟨404296,410156,345702,351562⟩ node14_0634 = true :=
  replay_fork (b := ⟨404296,410156,345702,351562⟩) row0633_ok row0634_ok

def node13_0634 : Tree := .fork row0632 node14_0634
theorem node13_0634_ok : replay ⟨404296,410156,339843,351562⟩ node13_0634 = true :=
  replay_fork (b := ⟨404296,410156,339843,351562⟩) row0632_ok node14_0634_ok

def node12_0634 : Tree := .fork node13_0631 node13_0634
theorem node12_0634_ok : replay ⟨398437,410156,339843,351562⟩ node12_0634 = true :=
  replay_fork (b := ⟨398437,410156,339843,351562⟩) node13_0631_ok node13_0634_ok

def node11_0634 : Tree := .fork row0628 node12_0634
theorem node11_0634_ok : replay ⟨398437,410156,328125,351562⟩ node11_0634 = true :=
  replay_fork (b := ⟨398437,410156,328125,351562⟩) row0628_ok node12_0634_ok

def node10_0635 : Tree := .fork node11_0634 row0635
theorem node10_0635_ok : replay ⟨398437,421875,328125,351562⟩ node10_0635 = true :=
  replay_fork (b := ⟨398437,421875,328125,351562⟩) node11_0634_ok row0635_ok

def node13_0637 : Tree := .fork row0636 row0637
theorem node13_0637_ok : replay ⟨398437,404296,351562,363281⟩ node13_0637 = true :=
  replay_fork (b := ⟨398437,404296,351562,363281⟩) row0636_ok row0637_ok

def node13_0639 : Tree := .fork row0638 row0639
theorem node13_0639_ok : replay ⟨404296,410156,351562,363281⟩ node13_0639 = true :=
  replay_fork (b := ⟨404296,410156,351562,363281⟩) row0638_ok row0639_ok

def node12_0639 : Tree := .fork node13_0637 node13_0639
theorem node12_0639_ok : replay ⟨398437,410156,351562,363281⟩ node12_0639 = true :=
  replay_fork (b := ⟨398437,410156,351562,363281⟩) node13_0637_ok node13_0639_ok

def node13_0641 : Tree := .fork row0640 row0641
theorem node13_0641_ok : replay ⟨398437,404296,363281,375000⟩ node13_0641 = true :=
  replay_fork (b := ⟨398437,404296,363281,375000⟩) row0640_ok row0641_ok

def node13_0643 : Tree := .fork row0642 row0643
theorem node13_0643_ok : replay ⟨404296,410156,363281,375000⟩ node13_0643 = true :=
  replay_fork (b := ⟨404296,410156,363281,375000⟩) row0642_ok row0643_ok

def node12_0643 : Tree := .fork node13_0641 node13_0643
theorem node12_0643_ok : replay ⟨398437,410156,363281,375000⟩ node12_0643 = true :=
  replay_fork (b := ⟨398437,410156,363281,375000⟩) node13_0641_ok node13_0643_ok

def node11_0643 : Tree := .fork node12_0639 node12_0643
theorem node11_0643_ok : replay ⟨398437,410156,351562,375000⟩ node11_0643 = true :=
  replay_fork (b := ⟨398437,410156,351562,375000⟩) node12_0639_ok node12_0643_ok

def node14_0645 : Tree := .fork row0644 row0645
theorem node14_0645_ok : replay ⟨410156,416015,351562,357421⟩ node14_0645 = true :=
  replay_fork (b := ⟨410156,416015,351562,357421⟩) row0644_ok row0645_ok

def node13_0646 : Tree := .fork node14_0645 row0646
theorem node13_0646_ok : replay ⟨410156,416015,351562,363281⟩ node13_0646 = true :=
  replay_fork (b := ⟨410156,416015,351562,363281⟩) node14_0645_ok row0646_ok

def node14_0649 : Tree := .fork row0648 row0649
theorem node14_0649_ok : replay ⟨416015,421875,357421,363281⟩ node14_0649 = true :=
  replay_fork (b := ⟨416015,421875,357421,363281⟩) row0648_ok row0649_ok

def node13_0649 : Tree := .fork row0647 node14_0649
theorem node13_0649_ok : replay ⟨416015,421875,351562,363281⟩ node13_0649 = true :=
  replay_fork (b := ⟨416015,421875,351562,363281⟩) row0647_ok node14_0649_ok

def node12_0649 : Tree := .fork node13_0646 node13_0649
theorem node12_0649_ok : replay ⟨410156,421875,351562,363281⟩ node12_0649 = true :=
  replay_fork (b := ⟨410156,421875,351562,363281⟩) node13_0646_ok node13_0649_ok

def node13_0651 : Tree := .fork row0650 row0651
theorem node13_0651_ok : replay ⟨410156,416015,363281,375000⟩ node13_0651 = true :=
  replay_fork (b := ⟨410156,416015,363281,375000⟩) row0650_ok row0651_ok

def node13_0653 : Tree := .fork row0652 row0653
theorem node13_0653_ok : replay ⟨416015,421875,363281,375000⟩ node13_0653 = true :=
  replay_fork (b := ⟨416015,421875,363281,375000⟩) row0652_ok row0653_ok

def node12_0653 : Tree := .fork node13_0651 node13_0653
theorem node12_0653_ok : replay ⟨410156,421875,363281,375000⟩ node12_0653 = true :=
  replay_fork (b := ⟨410156,421875,363281,375000⟩) node13_0651_ok node13_0653_ok

def node11_0653 : Tree := .fork node12_0649 node12_0653
theorem node11_0653_ok : replay ⟨410156,421875,351562,375000⟩ node11_0653 = true :=
  replay_fork (b := ⟨410156,421875,351562,375000⟩) node12_0649_ok node12_0653_ok

def node10_0653 : Tree := .fork node11_0643 node11_0653
theorem node10_0653_ok : replay ⟨398437,421875,351562,375000⟩ node10_0653 = true :=
  replay_fork (b := ⟨398437,421875,351562,375000⟩) node11_0643_ok node11_0653_ok

def node09_0653 : Tree := .fork node10_0635 node10_0653
theorem node09_0653_ok : replay ⟨398437,421875,328125,375000⟩ node09_0653 = true :=
  replay_fork (b := ⟨398437,421875,328125,375000⟩) node10_0635_ok node10_0653_ok

def node08_0653 : Tree := .fork node09_0627 node09_0653
theorem node08_0653_ok : replay ⟨375000,421875,328125,375000⟩ node08_0653 = true :=
  replay_fork (b := ⟨375000,421875,328125,375000⟩) node09_0627_ok node09_0653_ok

def node07_0653 : Tree := .fork node08_0591 node08_0653
theorem node07_0653_ok : replay ⟨375000,421875,281250,375000⟩ node07_0653 = true :=
  replay_fork (b := ⟨375000,421875,281250,375000⟩) node08_0591_ok node08_0653_ok

def node14_0658 : Tree := .fork row0657 row0658
theorem node14_0658_ok : replay ⟨421875,427734,363281,369140⟩ node14_0658 = true :=
  replay_fork (b := ⟨421875,427734,363281,369140⟩) row0657_ok row0658_ok

def node13_0659 : Tree := .fork node14_0658 row0659
theorem node13_0659_ok : replay ⟨421875,433593,363281,369140⟩ node13_0659 = true :=
  replay_fork (b := ⟨421875,433593,363281,369140⟩) node14_0658_ok row0659_ok

def node13_0661 : Tree := .fork row0660 row0661
theorem node13_0661_ok : replay ⟨421875,433593,369140,375000⟩ node13_0661 = true :=
  replay_fork (b := ⟨421875,433593,369140,375000⟩) row0660_ok row0661_ok

def node12_0661 : Tree := .fork node13_0659 node13_0661
theorem node12_0661_ok : replay ⟨421875,433593,363281,375000⟩ node12_0661 = true :=
  replay_fork (b := ⟨421875,433593,363281,375000⟩) node13_0659_ok node13_0661_ok

def node11_0662 : Tree := .fork node12_0661 row0662
theorem node11_0662_ok : replay ⟨421875,445312,363281,375000⟩ node11_0662 = true :=
  replay_fork (b := ⟨421875,445312,363281,375000⟩) node12_0661_ok row0662_ok

def node10_0662 : Tree := .fork row0656 node11_0662
theorem node10_0662_ok : replay ⟨421875,445312,351562,375000⟩ node10_0662 = true :=
  replay_fork (b := ⟨421875,445312,351562,375000⟩) row0656_ok node11_0662_ok

def node09_0662 : Tree := .fork row0655 node10_0662
theorem node09_0662_ok : replay ⟨421875,445312,328125,375000⟩ node09_0662 = true :=
  replay_fork (b := ⟨421875,445312,328125,375000⟩) row0655_ok node10_0662_ok

def node08_0663 : Tree := .fork node09_0662 row0663
theorem node08_0663_ok : replay ⟨421875,468750,328125,375000⟩ node08_0663 = true :=
  replay_fork (b := ⟨421875,468750,328125,375000⟩) node09_0662_ok row0663_ok

def node07_0663 : Tree := .fork row0654 node08_0663
theorem node07_0663_ok : replay ⟨421875,468750,281250,375000⟩ node07_0663 = true :=
  replay_fork (b := ⟨421875,468750,281250,375000⟩) row0654_ok node08_0663_ok

def node06_0663 : Tree := .fork node07_0653 node07_0663
theorem node06_0663_ok : replay ⟨375000,468750,281250,375000⟩ node06_0663 = true :=
  replay_fork (b := ⟨375000,468750,281250,375000⟩) node07_0653_ok node07_0663_ok

def node05_0663 : Tree := .fork row0580 node06_0663
theorem node05_0663_ok : replay ⟨375000,468750,187500,375000⟩ node05_0663 = true :=
  replay_fork (b := ⟨375000,468750,187500,375000⟩) row0580_ok node06_0663_ok

def node04_0664 : Tree := .fork node05_0663 row0664
theorem node04_0664_ok : replay ⟨375000,562500,187500,375000⟩ node04_0664 = true :=
  replay_fork (b := ⟨375000,562500,187500,375000⟩) node05_0663_ok row0664_ok

def node03_0664 : Tree := .fork row0579 node04_0664
theorem node03_0664_ok : replay ⟨375000,562500,0,375000⟩ node03_0664 = true :=
  replay_fork (b := ⟨375000,562500,0,375000⟩) row0579_ok node04_0664_ok

def node02_0665 : Tree := .fork node03_0664 row0665
theorem node02_0665_ok : replay ⟨375000,750000,0,375000⟩ node02_0665 = true :=
  replay_fork (b := ⟨375000,750000,0,375000⟩) node03_0664_ok row0665_ok

def node08_0668 : Tree := .fork row0667 row0668
theorem node08_0668_ok : replay ⟨380859,386718,375000,386718⟩ node08_0668 = true :=
  replay_fork (b := ⟨380859,386718,375000,386718⟩) row0667_ok row0668_ok

def node07_0668 : Tree := .fork row0666 node08_0668
theorem node07_0668_ok : replay ⟨375000,386718,375000,386718⟩ node07_0668 = true :=
  replay_fork (b := ⟨375000,386718,375000,386718⟩) row0666_ok node08_0668_ok

def node09_0670 : Tree := .fork row0669 row0670
theorem node09_0670_ok : replay ⟨386718,392577,375000,386718⟩ node09_0670 = true :=
  replay_fork (b := ⟨386718,392577,375000,386718⟩) row0669_ok row0670_ok

def node09_0672 : Tree := .fork row0671 row0672
theorem node09_0672_ok : replay ⟨392577,398437,375000,386718⟩ node09_0672 = true :=
  replay_fork (b := ⟨392577,398437,375000,386718⟩) row0671_ok row0672_ok

def node08_0672 : Tree := .fork node09_0670 node09_0672
theorem node08_0672_ok : replay ⟨386718,398437,375000,386718⟩ node08_0672 = true :=
  replay_fork (b := ⟨386718,398437,375000,386718⟩) node09_0670_ok node09_0672_ok

def node09_0675 : Tree := .fork row0674 row0675
theorem node09_0675_ok : replay ⟨392577,398437,386718,398437⟩ node09_0675 = true :=
  replay_fork (b := ⟨392577,398437,386718,398437⟩) row0674_ok row0675_ok

def node08_0675 : Tree := .fork row0673 node09_0675
theorem node08_0675_ok : replay ⟨386718,398437,386718,398437⟩ node08_0675 = true :=
  replay_fork (b := ⟨386718,398437,386718,398437⟩) row0673_ok node09_0675_ok

def node07_0675 : Tree := .fork node08_0672 node08_0675
theorem node07_0675_ok : replay ⟨386718,398437,375000,398437⟩ node07_0675 = true :=
  replay_fork (b := ⟨386718,398437,375000,398437⟩) node08_0672_ok node08_0675_ok

def node06_0675 : Tree := .fork node07_0668 node07_0675
theorem node06_0675_ok : replay ⟨375000,398437,375000,398437⟩ node06_0675 = true :=
  replay_fork (b := ⟨375000,398437,375000,398437⟩) node07_0668_ok node07_0675_ok

def node10_0677 : Tree := .fork row0676 row0677
theorem node10_0677_ok : replay ⟨398437,404296,375000,386718⟩ node10_0677 = true :=
  replay_fork (b := ⟨398437,404296,375000,386718⟩) row0676_ok row0677_ok

def node10_0679 : Tree := .fork row0678 row0679
theorem node10_0679_ok : replay ⟨404296,410156,375000,386718⟩ node10_0679 = true :=
  replay_fork (b := ⟨404296,410156,375000,386718⟩) row0678_ok row0679_ok

def node09_0679 : Tree := .fork node10_0677 node10_0679
theorem node09_0679_ok : replay ⟨398437,410156,375000,386718⟩ node09_0679 = true :=
  replay_fork (b := ⟨398437,410156,375000,386718⟩) node10_0677_ok node10_0679_ok

def node10_0681 : Tree := .fork row0680 row0681
theorem node10_0681_ok : replay ⟨398437,404296,386718,398437⟩ node10_0681 = true :=
  replay_fork (b := ⟨398437,404296,386718,398437⟩) row0680_ok row0681_ok

def node10_0683 : Tree := .fork row0682 row0683
theorem node10_0683_ok : replay ⟨404296,410156,386718,398437⟩ node10_0683 = true :=
  replay_fork (b := ⟨404296,410156,386718,398437⟩) row0682_ok row0683_ok

def node09_0683 : Tree := .fork node10_0681 node10_0683
theorem node09_0683_ok : replay ⟨398437,410156,386718,398437⟩ node09_0683 = true :=
  replay_fork (b := ⟨398437,410156,386718,398437⟩) node10_0681_ok node10_0683_ok

def node08_0683 : Tree := .fork node09_0679 node09_0683
theorem node08_0683_ok : replay ⟨398437,410156,375000,398437⟩ node08_0683 = true :=
  replay_fork (b := ⟨398437,410156,375000,398437⟩) node09_0679_ok node09_0683_ok

def node10_0685 : Tree := .fork row0684 row0685
theorem node10_0685_ok : replay ⟨410156,416015,375000,386718⟩ node10_0685 = true :=
  replay_fork (b := ⟨410156,416015,375000,386718⟩) row0684_ok row0685_ok

def node10_0687 : Tree := .fork row0686 row0687
theorem node10_0687_ok : replay ⟨416015,421875,375000,386718⟩ node10_0687 = true :=
  replay_fork (b := ⟨416015,421875,375000,386718⟩) row0686_ok row0687_ok

def node09_0687 : Tree := .fork node10_0685 node10_0687
theorem node09_0687_ok : replay ⟨410156,421875,375000,386718⟩ node09_0687 = true :=
  replay_fork (b := ⟨410156,421875,375000,386718⟩) node10_0685_ok node10_0687_ok

def node10_0689 : Tree := .fork row0688 row0689
theorem node10_0689_ok : replay ⟨410156,416015,386718,398437⟩ node10_0689 = true :=
  replay_fork (b := ⟨410156,416015,386718,398437⟩) row0688_ok row0689_ok

def node10_0691 : Tree := .fork row0690 row0691
theorem node10_0691_ok : replay ⟨416015,421875,386718,398437⟩ node10_0691 = true :=
  replay_fork (b := ⟨416015,421875,386718,398437⟩) row0690_ok row0691_ok

def node09_0691 : Tree := .fork node10_0689 node10_0691
theorem node09_0691_ok : replay ⟨410156,421875,386718,398437⟩ node09_0691 = true :=
  replay_fork (b := ⟨410156,421875,386718,398437⟩) node10_0689_ok node10_0691_ok

def node08_0691 : Tree := .fork node09_0687 node09_0691
theorem node08_0691_ok : replay ⟨410156,421875,375000,398437⟩ node08_0691 = true :=
  replay_fork (b := ⟨410156,421875,375000,398437⟩) node09_0687_ok node09_0691_ok

def node07_0691 : Tree := .fork node08_0683 node08_0691
theorem node07_0691_ok : replay ⟨398437,421875,375000,398437⟩ node07_0691 = true :=
  replay_fork (b := ⟨398437,421875,375000,398437⟩) node08_0683_ok node08_0691_ok

def node09_0694 : Tree := .fork row0693 row0694
theorem node09_0694_ok : replay ⟨404296,410156,398437,410156⟩ node09_0694 = true :=
  replay_fork (b := ⟨404296,410156,398437,410156⟩) row0693_ok row0694_ok

def node08_0694 : Tree := .fork row0692 node09_0694
theorem node08_0694_ok : replay ⟨398437,410156,398437,410156⟩ node08_0694 = true :=
  replay_fork (b := ⟨398437,410156,398437,410156⟩) row0692_ok node09_0694_ok

def node10_0696 : Tree := .fork row0695 row0696
theorem node10_0696_ok : replay ⟨410156,416015,398437,410156⟩ node10_0696 = true :=
  replay_fork (b := ⟨410156,416015,398437,410156⟩) row0695_ok row0696_ok

def node10_0698 : Tree := .fork row0697 row0698
theorem node10_0698_ok : replay ⟨416015,421875,398437,410156⟩ node10_0698 = true :=
  replay_fork (b := ⟨416015,421875,398437,410156⟩) row0697_ok row0698_ok

def node09_0698 : Tree := .fork node10_0696 node10_0698
theorem node09_0698_ok : replay ⟨410156,421875,398437,410156⟩ node09_0698 = true :=
  replay_fork (b := ⟨410156,421875,398437,410156⟩) node10_0696_ok node10_0698_ok

def node10_0701 : Tree := .fork row0700 row0701
theorem node10_0701_ok : replay ⟨416015,421875,410156,421875⟩ node10_0701 = true :=
  replay_fork (b := ⟨416015,421875,410156,421875⟩) row0700_ok row0701_ok

def node09_0701 : Tree := .fork row0699 node10_0701
theorem node09_0701_ok : replay ⟨410156,421875,410156,421875⟩ node09_0701 = true :=
  replay_fork (b := ⟨410156,421875,410156,421875⟩) row0699_ok node10_0701_ok

def node08_0701 : Tree := .fork node09_0698 node09_0701
theorem node08_0701_ok : replay ⟨410156,421875,398437,421875⟩ node08_0701 = true :=
  replay_fork (b := ⟨410156,421875,398437,421875⟩) node09_0698_ok node09_0701_ok

def node07_0701 : Tree := .fork node08_0694 node08_0701
theorem node07_0701_ok : replay ⟨398437,421875,398437,421875⟩ node07_0701 = true :=
  replay_fork (b := ⟨398437,421875,398437,421875⟩) node08_0694_ok node08_0701_ok

def node06_0701 : Tree := .fork node07_0691 node07_0701
theorem node06_0701_ok : replay ⟨398437,421875,375000,421875⟩ node06_0701 = true :=
  replay_fork (b := ⟨398437,421875,375000,421875⟩) node07_0691_ok node07_0701_ok

def node05_0701 : Tree := .fork node06_0675 node06_0701
theorem node05_0701_ok : replay ⟨375000,421875,375000,421875⟩ node05_0701 = true :=
  replay_fork (b := ⟨375000,421875,375000,421875⟩) node06_0675_ok node06_0701_ok

def node11_0703 : Tree := .fork row0702 row0703
theorem node11_0703_ok : replay ⟨421875,427734,375000,386718⟩ node11_0703 = true :=
  replay_fork (b := ⟨421875,427734,375000,386718⟩) row0702_ok row0703_ok

def node11_0705 : Tree := .fork row0704 row0705
theorem node11_0705_ok : replay ⟨427734,433593,375000,386718⟩ node11_0705 = true :=
  replay_fork (b := ⟨427734,433593,375000,386718⟩) row0704_ok row0705_ok

def node10_0705 : Tree := .fork node11_0703 node11_0705
theorem node10_0705_ok : replay ⟨421875,433593,375000,386718⟩ node10_0705 = true :=
  replay_fork (b := ⟨421875,433593,375000,386718⟩) node11_0703_ok node11_0705_ok

def node11_0707 : Tree := .fork row0706 row0707
theorem node11_0707_ok : replay ⟨421875,433593,386718,392577⟩ node11_0707 = true :=
  replay_fork (b := ⟨421875,433593,386718,392577⟩) row0706_ok row0707_ok

def node11_0709 : Tree := .fork row0708 row0709
theorem node11_0709_ok : replay ⟨421875,433593,392577,398437⟩ node11_0709 = true :=
  replay_fork (b := ⟨421875,433593,392577,398437⟩) row0708_ok row0709_ok

def node10_0709 : Tree := .fork node11_0707 node11_0709
theorem node10_0709_ok : replay ⟨421875,433593,386718,398437⟩ node10_0709 = true :=
  replay_fork (b := ⟨421875,433593,386718,398437⟩) node11_0707_ok node11_0709_ok

def node09_0709 : Tree := .fork node10_0705 node10_0709
theorem node09_0709_ok : replay ⟨421875,433593,375000,398437⟩ node09_0709 = true :=
  replay_fork (b := ⟨421875,433593,375000,398437⟩) node10_0705_ok node10_0709_ok

def node11_0711 : Tree := .fork row0710 row0711
theorem node11_0711_ok : replay ⟨433593,439452,375000,386718⟩ node11_0711 = true :=
  replay_fork (b := ⟨433593,439452,375000,386718⟩) row0710_ok row0711_ok

def node10_0712 : Tree := .fork node11_0711 row0712
theorem node10_0712_ok : replay ⟨433593,445312,375000,386718⟩ node10_0712 = true :=
  replay_fork (b := ⟨433593,445312,375000,386718⟩) node11_0711_ok row0712_ok

def node11_0714 : Tree := .fork row0713 row0714
theorem node11_0714_ok : replay ⟨433593,439452,386718,398437⟩ node11_0714 = true :=
  replay_fork (b := ⟨433593,439452,386718,398437⟩) row0713_ok row0714_ok

def node11_0716 : Tree := .fork row0715 row0716
theorem node11_0716_ok : replay ⟨439452,445312,386718,398437⟩ node11_0716 = true :=
  replay_fork (b := ⟨439452,445312,386718,398437⟩) row0715_ok row0716_ok

def node10_0716 : Tree := .fork node11_0714 node11_0716
theorem node10_0716_ok : replay ⟨433593,445312,386718,398437⟩ node10_0716 = true :=
  replay_fork (b := ⟨433593,445312,386718,398437⟩) node11_0714_ok node11_0716_ok

def node09_0716 : Tree := .fork node10_0712 node10_0716
theorem node09_0716_ok : replay ⟨433593,445312,375000,398437⟩ node09_0716 = true :=
  replay_fork (b := ⟨433593,445312,375000,398437⟩) node10_0712_ok node10_0716_ok

def node08_0716 : Tree := .fork node09_0709 node09_0716
theorem node08_0716_ok : replay ⟨421875,445312,375000,398437⟩ node08_0716 = true :=
  replay_fork (b := ⟨421875,445312,375000,398437⟩) node09_0709_ok node09_0716_ok

def node11_0718 : Tree := .fork row0717 row0718
theorem node11_0718_ok : replay ⟨421875,433593,398437,404296⟩ node11_0718 = true :=
  replay_fork (b := ⟨421875,433593,398437,404296⟩) row0717_ok row0718_ok

def node11_0720 : Tree := .fork row0719 row0720
theorem node11_0720_ok : replay ⟨421875,433593,404296,410156⟩ node11_0720 = true :=
  replay_fork (b := ⟨421875,433593,404296,410156⟩) row0719_ok row0720_ok

def node10_0720 : Tree := .fork node11_0718 node11_0720
theorem node10_0720_ok : replay ⟨421875,433593,398437,410156⟩ node10_0720 = true :=
  replay_fork (b := ⟨421875,433593,398437,410156⟩) node11_0718_ok node11_0720_ok

def node11_0722 : Tree := .fork row0721 row0722
theorem node11_0722_ok : replay ⟨433593,439452,398437,410156⟩ node11_0722 = true :=
  replay_fork (b := ⟨433593,439452,398437,410156⟩) row0721_ok row0722_ok

def node11_0724 : Tree := .fork row0723 row0724
theorem node11_0724_ok : replay ⟨439452,445312,398437,410156⟩ node11_0724 = true :=
  replay_fork (b := ⟨439452,445312,398437,410156⟩) row0723_ok row0724_ok

def node10_0724 : Tree := .fork node11_0722 node11_0724
theorem node10_0724_ok : replay ⟨433593,445312,398437,410156⟩ node10_0724 = true :=
  replay_fork (b := ⟨433593,445312,398437,410156⟩) node11_0722_ok node11_0724_ok

def node09_0724 : Tree := .fork node10_0720 node10_0724
theorem node09_0724_ok : replay ⟨421875,445312,398437,410156⟩ node09_0724 = true :=
  replay_fork (b := ⟨421875,445312,398437,410156⟩) node10_0720_ok node10_0724_ok

def node11_0726 : Tree := .fork row0725 row0726
theorem node11_0726_ok : replay ⟨421875,433593,410156,416015⟩ node11_0726 = true :=
  replay_fork (b := ⟨421875,433593,410156,416015⟩) row0725_ok row0726_ok

def node11_0728 : Tree := .fork row0727 row0728
theorem node11_0728_ok : replay ⟨421875,433593,416015,421875⟩ node11_0728 = true :=
  replay_fork (b := ⟨421875,433593,416015,421875⟩) row0727_ok row0728_ok

def node10_0728 : Tree := .fork node11_0726 node11_0728
theorem node10_0728_ok : replay ⟨421875,433593,410156,421875⟩ node10_0728 = true :=
  replay_fork (b := ⟨421875,433593,410156,421875⟩) node11_0726_ok node11_0728_ok

def node11_0730 : Tree := .fork row0729 row0730
theorem node11_0730_ok : replay ⟨433593,439452,410156,421875⟩ node11_0730 = true :=
  replay_fork (b := ⟨433593,439452,410156,421875⟩) row0729_ok row0730_ok

def node11_0732 : Tree := .fork row0731 row0732
theorem node11_0732_ok : replay ⟨439452,445312,410156,421875⟩ node11_0732 = true :=
  replay_fork (b := ⟨439452,445312,410156,421875⟩) row0731_ok row0732_ok

def node10_0732 : Tree := .fork node11_0730 node11_0732
theorem node10_0732_ok : replay ⟨433593,445312,410156,421875⟩ node10_0732 = true :=
  replay_fork (b := ⟨433593,445312,410156,421875⟩) node11_0730_ok node11_0732_ok

def node09_0732 : Tree := .fork node10_0728 node10_0732
theorem node09_0732_ok : replay ⟨421875,445312,410156,421875⟩ node09_0732 = true :=
  replay_fork (b := ⟨421875,445312,410156,421875⟩) node10_0728_ok node10_0732_ok

def node08_0732 : Tree := .fork node09_0724 node09_0732
theorem node08_0732_ok : replay ⟨421875,445312,398437,421875⟩ node08_0732 = true :=
  replay_fork (b := ⟨421875,445312,398437,421875⟩) node09_0724_ok node09_0732_ok

def node07_0732 : Tree := .fork node08_0716 node08_0732
theorem node07_0732_ok : replay ⟨421875,445312,375000,421875⟩ node07_0732 = true :=
  replay_fork (b := ⟨421875,445312,375000,421875⟩) node08_0716_ok node08_0732_ok

def node11_0735 : Tree := .fork row0734 row0735
theorem node11_0735_ok : replay ⟨445312,451171,386718,398437⟩ node11_0735 = true :=
  replay_fork (b := ⟨445312,451171,386718,398437⟩) row0734_ok row0735_ok

def node10_0736 : Tree := .fork node11_0735 row0736
theorem node10_0736_ok : replay ⟨445312,457031,386718,398437⟩ node10_0736 = true :=
  replay_fork (b := ⟨445312,457031,386718,398437⟩) node11_0735_ok row0736_ok

def node09_0736 : Tree := .fork row0733 node10_0736
theorem node09_0736_ok : replay ⟨445312,457031,375000,398437⟩ node09_0736 = true :=
  replay_fork (b := ⟨445312,457031,375000,398437⟩) row0733_ok node10_0736_ok

def node08_0737 : Tree := .fork node09_0736 row0737
theorem node08_0737_ok : replay ⟨445312,468750,375000,398437⟩ node08_0737 = true :=
  replay_fork (b := ⟨445312,468750,375000,398437⟩) node09_0736_ok row0737_ok

def node11_0739 : Tree := .fork row0738 row0739
theorem node11_0739_ok : replay ⟨445312,451171,398437,410156⟩ node11_0739 = true :=
  replay_fork (b := ⟨445312,451171,398437,410156⟩) row0738_ok row0739_ok

def node11_0741 : Tree := .fork row0740 row0741
theorem node11_0741_ok : replay ⟨451171,457031,398437,410156⟩ node11_0741 = true :=
  replay_fork (b := ⟨451171,457031,398437,410156⟩) row0740_ok row0741_ok

def node10_0741 : Tree := .fork node11_0739 node11_0741
theorem node10_0741_ok : replay ⟨445312,457031,398437,410156⟩ node10_0741 = true :=
  replay_fork (b := ⟨445312,457031,398437,410156⟩) node11_0739_ok node11_0741_ok

def node11_0743 : Tree := .fork row0742 row0743
theorem node11_0743_ok : replay ⟨445312,451171,410156,421875⟩ node11_0743 = true :=
  replay_fork (b := ⟨445312,451171,410156,421875⟩) row0742_ok row0743_ok

def node11_0745 : Tree := .fork row0744 row0745
theorem node11_0745_ok : replay ⟨451171,457031,410156,421875⟩ node11_0745 = true :=
  replay_fork (b := ⟨451171,457031,410156,421875⟩) row0744_ok row0745_ok

def node10_0745 : Tree := .fork node11_0743 node11_0745
theorem node10_0745_ok : replay ⟨445312,457031,410156,421875⟩ node10_0745 = true :=
  replay_fork (b := ⟨445312,457031,410156,421875⟩) node11_0743_ok node11_0745_ok

def node09_0745 : Tree := .fork node10_0741 node10_0745
theorem node09_0745_ok : replay ⟨445312,457031,398437,421875⟩ node09_0745 = true :=
  replay_fork (b := ⟨445312,457031,398437,421875⟩) node10_0741_ok node10_0745_ok

def node11_0747 : Tree := .fork row0746 row0747
theorem node11_0747_ok : replay ⟨457031,462890,398437,410156⟩ node11_0747 = true :=
  replay_fork (b := ⟨457031,462890,398437,410156⟩) row0746_ok row0747_ok

def node10_0748 : Tree := .fork node11_0747 row0748
theorem node10_0748_ok : replay ⟨457031,468750,398437,410156⟩ node10_0748 = true :=
  replay_fork (b := ⟨457031,468750,398437,410156⟩) node11_0747_ok row0748_ok

def node11_0750 : Tree := .fork row0749 row0750
theorem node11_0750_ok : replay ⟨457031,462890,410156,421875⟩ node11_0750 = true :=
  replay_fork (b := ⟨457031,462890,410156,421875⟩) row0749_ok row0750_ok

def node11_0752 : Tree := .fork row0751 row0752
theorem node11_0752_ok : replay ⟨462890,468750,410156,421875⟩ node11_0752 = true :=
  replay_fork (b := ⟨462890,468750,410156,421875⟩) row0751_ok row0752_ok

def node10_0752 : Tree := .fork node11_0750 node11_0752
theorem node10_0752_ok : replay ⟨457031,468750,410156,421875⟩ node10_0752 = true :=
  replay_fork (b := ⟨457031,468750,410156,421875⟩) node11_0750_ok node11_0752_ok

def node09_0752 : Tree := .fork node10_0748 node10_0752
theorem node09_0752_ok : replay ⟨457031,468750,398437,421875⟩ node09_0752 = true :=
  replay_fork (b := ⟨457031,468750,398437,421875⟩) node10_0748_ok node10_0752_ok

def node08_0752 : Tree := .fork node09_0745 node09_0752
theorem node08_0752_ok : replay ⟨445312,468750,398437,421875⟩ node08_0752 = true :=
  replay_fork (b := ⟨445312,468750,398437,421875⟩) node09_0745_ok node09_0752_ok

def node07_0752 : Tree := .fork node08_0737 node08_0752
theorem node07_0752_ok : replay ⟨445312,468750,375000,421875⟩ node07_0752 = true :=
  replay_fork (b := ⟨445312,468750,375000,421875⟩) node08_0737_ok node08_0752_ok

def node06_0752 : Tree := .fork node07_0732 node07_0752
theorem node06_0752_ok : replay ⟨421875,468750,375000,421875⟩ node06_0752 = true :=
  replay_fork (b := ⟨421875,468750,375000,421875⟩) node07_0732_ok node07_0752_ok

def node09_0755 : Tree := .fork row0754 row0755
theorem node09_0755_ok : replay ⟨427734,433593,421875,433593⟩ node09_0755 = true :=
  replay_fork (b := ⟨427734,433593,421875,433593⟩) row0754_ok row0755_ok

def node08_0755 : Tree := .fork row0753 node09_0755
theorem node08_0755_ok : replay ⟨421875,433593,421875,433593⟩ node08_0755 = true :=
  replay_fork (b := ⟨421875,433593,421875,433593⟩) row0753_ok node09_0755_ok

def node10_0757 : Tree := .fork row0756 row0757
theorem node10_0757_ok : replay ⟨433593,439452,421875,433593⟩ node10_0757 = true :=
  replay_fork (b := ⟨433593,439452,421875,433593⟩) row0756_ok row0757_ok

def node10_0759 : Tree := .fork row0758 row0759
theorem node10_0759_ok : replay ⟨439452,445312,421875,433593⟩ node10_0759 = true :=
  replay_fork (b := ⟨439452,445312,421875,433593⟩) row0758_ok row0759_ok

def node09_0759 : Tree := .fork node10_0757 node10_0759
theorem node09_0759_ok : replay ⟨433593,445312,421875,433593⟩ node09_0759 = true :=
  replay_fork (b := ⟨433593,445312,421875,433593⟩) node10_0757_ok node10_0759_ok

def node10_0762 : Tree := .fork row0761 row0762
theorem node10_0762_ok : replay ⟨439452,445312,433593,445312⟩ node10_0762 = true :=
  replay_fork (b := ⟨439452,445312,433593,445312⟩) row0761_ok row0762_ok

def node09_0762 : Tree := .fork row0760 node10_0762
theorem node09_0762_ok : replay ⟨433593,445312,433593,445312⟩ node09_0762 = true :=
  replay_fork (b := ⟨433593,445312,433593,445312⟩) row0760_ok node10_0762_ok

def node08_0762 : Tree := .fork node09_0759 node09_0762
theorem node08_0762_ok : replay ⟨433593,445312,421875,445312⟩ node08_0762 = true :=
  replay_fork (b := ⟨433593,445312,421875,445312⟩) node09_0759_ok node09_0762_ok

def node07_0762 : Tree := .fork node08_0755 node08_0762
theorem node07_0762_ok : replay ⟨421875,445312,421875,445312⟩ node07_0762 = true :=
  replay_fork (b := ⟨421875,445312,421875,445312⟩) node08_0755_ok node08_0762_ok

def node11_0764 : Tree := .fork row0763 row0764
theorem node11_0764_ok : replay ⟨445312,451171,421875,433593⟩ node11_0764 = true :=
  replay_fork (b := ⟨445312,451171,421875,433593⟩) row0763_ok row0764_ok

def node11_0766 : Tree := .fork row0765 row0766
theorem node11_0766_ok : replay ⟨451171,457031,421875,433593⟩ node11_0766 = true :=
  replay_fork (b := ⟨451171,457031,421875,433593⟩) row0765_ok row0766_ok

def node10_0766 : Tree := .fork node11_0764 node11_0766
theorem node10_0766_ok : replay ⟨445312,457031,421875,433593⟩ node10_0766 = true :=
  replay_fork (b := ⟨445312,457031,421875,433593⟩) node11_0764_ok node11_0766_ok

def node11_0768 : Tree := .fork row0767 row0768
theorem node11_0768_ok : replay ⟨445312,451171,433593,445312⟩ node11_0768 = true :=
  replay_fork (b := ⟨445312,451171,433593,445312⟩) row0767_ok row0768_ok

def node11_0770 : Tree := .fork row0769 row0770
theorem node11_0770_ok : replay ⟨451171,457031,433593,445312⟩ node11_0770 = true :=
  replay_fork (b := ⟨451171,457031,433593,445312⟩) row0769_ok row0770_ok

def node10_0770 : Tree := .fork node11_0768 node11_0770
theorem node10_0770_ok : replay ⟨445312,457031,433593,445312⟩ node10_0770 = true :=
  replay_fork (b := ⟨445312,457031,433593,445312⟩) node11_0768_ok node11_0770_ok

def node09_0770 : Tree := .fork node10_0766 node10_0770
theorem node09_0770_ok : replay ⟨445312,457031,421875,445312⟩ node09_0770 = true :=
  replay_fork (b := ⟨445312,457031,421875,445312⟩) node10_0766_ok node10_0770_ok

def node11_0772 : Tree := .fork row0771 row0772
theorem node11_0772_ok : replay ⟨457031,462890,421875,433593⟩ node11_0772 = true :=
  replay_fork (b := ⟨457031,462890,421875,433593⟩) row0771_ok row0772_ok

def node11_0774 : Tree := .fork row0773 row0774
theorem node11_0774_ok : replay ⟨462890,468750,421875,433593⟩ node11_0774 = true :=
  replay_fork (b := ⟨462890,468750,421875,433593⟩) row0773_ok row0774_ok

def node10_0774 : Tree := .fork node11_0772 node11_0774
theorem node10_0774_ok : replay ⟨457031,468750,421875,433593⟩ node10_0774 = true :=
  replay_fork (b := ⟨457031,468750,421875,433593⟩) node11_0772_ok node11_0774_ok

def node11_0776 : Tree := .fork row0775 row0776
theorem node11_0776_ok : replay ⟨457031,462890,433593,445312⟩ node11_0776 = true :=
  replay_fork (b := ⟨457031,462890,433593,445312⟩) row0775_ok row0776_ok

def node11_0778 : Tree := .fork row0777 row0778
theorem node11_0778_ok : replay ⟨462890,468750,433593,445312⟩ node11_0778 = true :=
  replay_fork (b := ⟨462890,468750,433593,445312⟩) row0777_ok row0778_ok

def node10_0778 : Tree := .fork node11_0776 node11_0778
theorem node10_0778_ok : replay ⟨457031,468750,433593,445312⟩ node10_0778 = true :=
  replay_fork (b := ⟨457031,468750,433593,445312⟩) node11_0776_ok node11_0778_ok

def node09_0778 : Tree := .fork node10_0774 node10_0778
theorem node09_0778_ok : replay ⟨457031,468750,421875,445312⟩ node09_0778 = true :=
  replay_fork (b := ⟨457031,468750,421875,445312⟩) node10_0774_ok node10_0778_ok

def node08_0778 : Tree := .fork node09_0770 node09_0778
theorem node08_0778_ok : replay ⟨445312,468750,421875,445312⟩ node08_0778 = true :=
  replay_fork (b := ⟨445312,468750,421875,445312⟩) node09_0770_ok node09_0778_ok

def node10_0781 : Tree := .fork row0780 row0781
theorem node10_0781_ok : replay ⟨451171,457031,445312,457031⟩ node10_0781 = true :=
  replay_fork (b := ⟨451171,457031,445312,457031⟩) row0780_ok row0781_ok

def node09_0781 : Tree := .fork row0779 node10_0781
theorem node09_0781_ok : replay ⟨445312,457031,445312,457031⟩ node09_0781 = true :=
  replay_fork (b := ⟨445312,457031,445312,457031⟩) row0779_ok node10_0781_ok

def node11_0783 : Tree := .fork row0782 row0783
theorem node11_0783_ok : replay ⟨457031,462890,445312,457031⟩ node11_0783 = true :=
  replay_fork (b := ⟨457031,462890,445312,457031⟩) row0782_ok row0783_ok

def node11_0785 : Tree := .fork row0784 row0785
theorem node11_0785_ok : replay ⟨462890,468750,445312,457031⟩ node11_0785 = true :=
  replay_fork (b := ⟨462890,468750,445312,457031⟩) row0784_ok row0785_ok

def node10_0785 : Tree := .fork node11_0783 node11_0785
theorem node10_0785_ok : replay ⟨457031,468750,445312,457031⟩ node10_0785 = true :=
  replay_fork (b := ⟨457031,468750,445312,457031⟩) node11_0783_ok node11_0785_ok

def node11_0788 : Tree := .fork row0787 row0788
theorem node11_0788_ok : replay ⟨462890,468750,457031,468750⟩ node11_0788 = true :=
  replay_fork (b := ⟨462890,468750,457031,468750⟩) row0787_ok row0788_ok

def node10_0788 : Tree := .fork row0786 node11_0788
theorem node10_0788_ok : replay ⟨457031,468750,457031,468750⟩ node10_0788 = true :=
  replay_fork (b := ⟨457031,468750,457031,468750⟩) row0786_ok node11_0788_ok

def node09_0788 : Tree := .fork node10_0785 node10_0788
theorem node09_0788_ok : replay ⟨457031,468750,445312,468750⟩ node09_0788 = true :=
  replay_fork (b := ⟨457031,468750,445312,468750⟩) node10_0785_ok node10_0788_ok

def node08_0788 : Tree := .fork node09_0781 node09_0788
theorem node08_0788_ok : replay ⟨445312,468750,445312,468750⟩ node08_0788 = true :=
  replay_fork (b := ⟨445312,468750,445312,468750⟩) node09_0781_ok node09_0788_ok

def node07_0788 : Tree := .fork node08_0778 node08_0788
theorem node07_0788_ok : replay ⟨445312,468750,421875,468750⟩ node07_0788 = true :=
  replay_fork (b := ⟨445312,468750,421875,468750⟩) node08_0778_ok node08_0788_ok

def node06_0788 : Tree := .fork node07_0762 node07_0788
theorem node06_0788_ok : replay ⟨421875,468750,421875,468750⟩ node06_0788 = true :=
  replay_fork (b := ⟨421875,468750,421875,468750⟩) node07_0762_ok node07_0788_ok

def node05_0788 : Tree := .fork node06_0752 node06_0788
theorem node05_0788_ok : replay ⟨421875,468750,375000,468750⟩ node05_0788 = true :=
  replay_fork (b := ⟨421875,468750,375000,468750⟩) node06_0752_ok node06_0788_ok

def node04_0788 : Tree := .fork node05_0701 node05_0788
theorem node04_0788_ok : replay ⟨375000,468750,375000,468750⟩ node04_0788 = true :=
  replay_fork (b := ⟨375000,468750,375000,468750⟩) node05_0701_ok node05_0788_ok

def node12_0793 : Tree := .fork row0792 row0793
theorem node12_0793_ok : replay ⟨468750,480468,416015,421875⟩ node12_0793 = true :=
  replay_fork (b := ⟨468750,480468,416015,421875⟩) row0792_ok row0793_ok

def node11_0793 : Tree := .fork row0791 node12_0793
theorem node11_0793_ok : replay ⟨468750,480468,410156,421875⟩ node11_0793 = true :=
  replay_fork (b := ⟨468750,480468,410156,421875⟩) row0791_ok node12_0793_ok

def node10_0794 : Tree := .fork node11_0793 row0794
theorem node10_0794_ok : replay ⟨468750,492187,410156,421875⟩ node10_0794 = true :=
  replay_fork (b := ⟨468750,492187,410156,421875⟩) node11_0793_ok row0794_ok

def node09_0794 : Tree := .fork row0790 node10_0794
theorem node09_0794_ok : replay ⟨468750,492187,398437,421875⟩ node09_0794 = true :=
  replay_fork (b := ⟨468750,492187,398437,421875⟩) row0790_ok node10_0794_ok

def node08_0794 : Tree := .fork row0789 node09_0794
theorem node08_0794_ok : replay ⟨468750,492187,375000,421875⟩ node08_0794 = true :=
  replay_fork (b := ⟨468750,492187,375000,421875⟩) row0789_ok node09_0794_ok

def node07_0795 : Tree := .fork node08_0794 row0795
theorem node07_0795_ok : replay ⟨468750,515625,375000,421875⟩ node07_0795 = true :=
  replay_fork (b := ⟨468750,515625,375000,421875⟩) node08_0794_ok row0795_ok

def node12_0797 : Tree := .fork row0796 row0797
theorem node12_0797_ok : replay ⟨468750,474609,421875,433593⟩ node12_0797 = true :=
  replay_fork (b := ⟨468750,474609,421875,433593⟩) row0796_ok row0797_ok

def node12_0799 : Tree := .fork row0798 row0799
theorem node12_0799_ok : replay ⟨474609,480468,421875,433593⟩ node12_0799 = true :=
  replay_fork (b := ⟨474609,480468,421875,433593⟩) row0798_ok row0799_ok

def node11_0799 : Tree := .fork node12_0797 node12_0799
theorem node11_0799_ok : replay ⟨468750,480468,421875,433593⟩ node11_0799 = true :=
  replay_fork (b := ⟨468750,480468,421875,433593⟩) node12_0797_ok node12_0799_ok

def node12_0801 : Tree := .fork row0800 row0801
theorem node12_0801_ok : replay ⟨468750,480468,433593,439452⟩ node12_0801 = true :=
  replay_fork (b := ⟨468750,480468,433593,439452⟩) row0800_ok row0801_ok

def node12_0803 : Tree := .fork row0802 row0803
theorem node12_0803_ok : replay ⟨468750,480468,439452,445312⟩ node12_0803 = true :=
  replay_fork (b := ⟨468750,480468,439452,445312⟩) row0802_ok row0803_ok

def node11_0803 : Tree := .fork node12_0801 node12_0803
theorem node11_0803_ok : replay ⟨468750,480468,433593,445312⟩ node11_0803 = true :=
  replay_fork (b := ⟨468750,480468,433593,445312⟩) node12_0801_ok node12_0803_ok

def node10_0803 : Tree := .fork node11_0799 node11_0803
theorem node10_0803_ok : replay ⟨468750,480468,421875,445312⟩ node10_0803 = true :=
  replay_fork (b := ⟨468750,480468,421875,445312⟩) node11_0799_ok node11_0803_ok

def node12_0806 : Tree := .fork row0805 row0806
theorem node12_0806_ok : replay ⟨480468,486327,433593,445312⟩ node12_0806 = true :=
  replay_fork (b := ⟨480468,486327,433593,445312⟩) row0805_ok row0806_ok

def node12_0808 : Tree := .fork row0807 row0808
theorem node12_0808_ok : replay ⟨486327,492187,433593,445312⟩ node12_0808 = true :=
  replay_fork (b := ⟨486327,492187,433593,445312⟩) row0807_ok row0808_ok

def node11_0808 : Tree := .fork node12_0806 node12_0808
theorem node11_0808_ok : replay ⟨480468,492187,433593,445312⟩ node11_0808 = true :=
  replay_fork (b := ⟨480468,492187,433593,445312⟩) node12_0806_ok node12_0808_ok

def node10_0808 : Tree := .fork row0804 node11_0808
theorem node10_0808_ok : replay ⟨480468,492187,421875,445312⟩ node10_0808 = true :=
  replay_fork (b := ⟨480468,492187,421875,445312⟩) row0804_ok node11_0808_ok

def node09_0808 : Tree := .fork node10_0803 node10_0808
theorem node09_0808_ok : replay ⟨468750,492187,421875,445312⟩ node09_0808 = true :=
  replay_fork (b := ⟨468750,492187,421875,445312⟩) node10_0803_ok node10_0808_ok

def node12_0810 : Tree := .fork row0809 row0810
theorem node12_0810_ok : replay ⟨468750,480468,445312,451171⟩ node12_0810 = true :=
  replay_fork (b := ⟨468750,480468,445312,451171⟩) row0809_ok row0810_ok

def node12_0812 : Tree := .fork row0811 row0812
theorem node12_0812_ok : replay ⟨468750,480468,451171,457031⟩ node12_0812 = true :=
  replay_fork (b := ⟨468750,480468,451171,457031⟩) row0811_ok row0812_ok

def node11_0812 : Tree := .fork node12_0810 node12_0812
theorem node11_0812_ok : replay ⟨468750,480468,445312,457031⟩ node11_0812 = true :=
  replay_fork (b := ⟨468750,480468,445312,457031⟩) node12_0810_ok node12_0812_ok

def node12_0814 : Tree := .fork row0813 row0814
theorem node12_0814_ok : replay ⟨480468,486327,445312,457031⟩ node12_0814 = true :=
  replay_fork (b := ⟨480468,486327,445312,457031⟩) row0813_ok row0814_ok

def node12_0816 : Tree := .fork row0815 row0816
theorem node12_0816_ok : replay ⟨486327,492187,445312,457031⟩ node12_0816 = true :=
  replay_fork (b := ⟨486327,492187,445312,457031⟩) row0815_ok row0816_ok

def node11_0816 : Tree := .fork node12_0814 node12_0816
theorem node11_0816_ok : replay ⟨480468,492187,445312,457031⟩ node11_0816 = true :=
  replay_fork (b := ⟨480468,492187,445312,457031⟩) node12_0814_ok node12_0816_ok

def node10_0816 : Tree := .fork node11_0812 node11_0816
theorem node10_0816_ok : replay ⟨468750,492187,445312,457031⟩ node10_0816 = true :=
  replay_fork (b := ⟨468750,492187,445312,457031⟩) node11_0812_ok node11_0816_ok

def node12_0818 : Tree := .fork row0817 row0818
theorem node12_0818_ok : replay ⟨468750,480468,457031,462890⟩ node12_0818 = true :=
  replay_fork (b := ⟨468750,480468,457031,462890⟩) row0817_ok row0818_ok

def node12_0820 : Tree := .fork row0819 row0820
theorem node12_0820_ok : replay ⟨468750,480468,462890,468750⟩ node12_0820 = true :=
  replay_fork (b := ⟨468750,480468,462890,468750⟩) row0819_ok row0820_ok

def node11_0820 : Tree := .fork node12_0818 node12_0820
theorem node11_0820_ok : replay ⟨468750,480468,457031,468750⟩ node11_0820 = true :=
  replay_fork (b := ⟨468750,480468,457031,468750⟩) node12_0818_ok node12_0820_ok

def node12_0822 : Tree := .fork row0821 row0822
theorem node12_0822_ok : replay ⟨480468,486327,457031,468750⟩ node12_0822 = true :=
  replay_fork (b := ⟨480468,486327,457031,468750⟩) row0821_ok row0822_ok

def node12_0824 : Tree := .fork row0823 row0824
theorem node12_0824_ok : replay ⟨486327,492187,457031,468750⟩ node12_0824 = true :=
  replay_fork (b := ⟨486327,492187,457031,468750⟩) row0823_ok row0824_ok

def node11_0824 : Tree := .fork node12_0822 node12_0824
theorem node11_0824_ok : replay ⟨480468,492187,457031,468750⟩ node11_0824 = true :=
  replay_fork (b := ⟨480468,492187,457031,468750⟩) node12_0822_ok node12_0824_ok

def node10_0824 : Tree := .fork node11_0820 node11_0824
theorem node10_0824_ok : replay ⟨468750,492187,457031,468750⟩ node10_0824 = true :=
  replay_fork (b := ⟨468750,492187,457031,468750⟩) node11_0820_ok node11_0824_ok

def node09_0824 : Tree := .fork node10_0816 node10_0824
theorem node09_0824_ok : replay ⟨468750,492187,445312,468750⟩ node09_0824 = true :=
  replay_fork (b := ⟨468750,492187,445312,468750⟩) node10_0816_ok node10_0824_ok

def node08_0824 : Tree := .fork node09_0808 node09_0824
theorem node08_0824_ok : replay ⟨468750,492187,421875,468750⟩ node08_0824 = true :=
  replay_fork (b := ⟨468750,492187,421875,468750⟩) node09_0808_ok node09_0824_ok

def node12_0827 : Tree := .fork row0826 row0827
theorem node12_0827_ok : replay ⟨492187,498046,445312,457031⟩ node12_0827 = true :=
  replay_fork (b := ⟨492187,498046,445312,457031⟩) row0826_ok row0827_ok

def node11_0828 : Tree := .fork node12_0827 row0828
theorem node11_0828_ok : replay ⟨492187,503906,445312,457031⟩ node11_0828 = true :=
  replay_fork (b := ⟨492187,503906,445312,457031⟩) node12_0827_ok row0828_ok

def node12_0830 : Tree := .fork row0829 row0830
theorem node12_0830_ok : replay ⟨492187,498046,457031,468750⟩ node12_0830 = true :=
  replay_fork (b := ⟨492187,498046,457031,468750⟩) row0829_ok row0830_ok

def node12_0832 : Tree := .fork row0831 row0832
theorem node12_0832_ok : replay ⟨498046,503906,457031,468750⟩ node12_0832 = true :=
  replay_fork (b := ⟨498046,503906,457031,468750⟩) row0831_ok row0832_ok

def node11_0832 : Tree := .fork node12_0830 node12_0832
theorem node11_0832_ok : replay ⟨492187,503906,457031,468750⟩ node11_0832 = true :=
  replay_fork (b := ⟨492187,503906,457031,468750⟩) node12_0830_ok node12_0832_ok

def node10_0832 : Tree := .fork node11_0828 node11_0832
theorem node10_0832_ok : replay ⟨492187,503906,445312,468750⟩ node10_0832 = true :=
  replay_fork (b := ⟨492187,503906,445312,468750⟩) node11_0828_ok node11_0832_ok

def node12_0835 : Tree := .fork row0834 row0835
theorem node12_0835_ok : replay ⟨503906,509765,457031,468750⟩ node12_0835 = true :=
  replay_fork (b := ⟨503906,509765,457031,468750⟩) row0834_ok row0835_ok

def node11_0836 : Tree := .fork node12_0835 row0836
theorem node11_0836_ok : replay ⟨503906,515625,457031,468750⟩ node11_0836 = true :=
  replay_fork (b := ⟨503906,515625,457031,468750⟩) node12_0835_ok row0836_ok

def node10_0836 : Tree := .fork row0833 node11_0836
theorem node10_0836_ok : replay ⟨503906,515625,445312,468750⟩ node10_0836 = true :=
  replay_fork (b := ⟨503906,515625,445312,468750⟩) row0833_ok node11_0836_ok

def node09_0836 : Tree := .fork node10_0832 node10_0836
theorem node09_0836_ok : replay ⟨492187,515625,445312,468750⟩ node09_0836 = true :=
  replay_fork (b := ⟨492187,515625,445312,468750⟩) node10_0832_ok node10_0836_ok

def node08_0836 : Tree := .fork row0825 node09_0836
theorem node08_0836_ok : replay ⟨492187,515625,421875,468750⟩ node08_0836 = true :=
  replay_fork (b := ⟨492187,515625,421875,468750⟩) row0825_ok node09_0836_ok

def node07_0836 : Tree := .fork node08_0824 node08_0836
theorem node07_0836_ok : replay ⟨468750,515625,421875,468750⟩ node07_0836 = true :=
  replay_fork (b := ⟨468750,515625,421875,468750⟩) node08_0824_ok node08_0836_ok

def node06_0836 : Tree := .fork node07_0795 node07_0836
theorem node06_0836_ok : replay ⟨468750,515625,375000,468750⟩ node06_0836 = true :=
  replay_fork (b := ⟨468750,515625,375000,468750⟩) node07_0795_ok node07_0836_ok

def node07_0839 : Tree := .fork row0838 row0839
theorem node07_0839_ok : replay ⟨515625,562500,421875,468750⟩ node07_0839 = true :=
  replay_fork (b := ⟨515625,562500,421875,468750⟩) row0838_ok row0839_ok

def node06_0839 : Tree := .fork row0837 node07_0839
theorem node06_0839_ok : replay ⟨515625,562500,375000,468750⟩ node06_0839 = true :=
  replay_fork (b := ⟨515625,562500,375000,468750⟩) row0837_ok node07_0839_ok

def node05_0839 : Tree := .fork node06_0836 node06_0839
theorem node05_0839_ok : replay ⟨468750,562500,375000,468750⟩ node05_0839 = true :=
  replay_fork (b := ⟨468750,562500,375000,468750⟩) node06_0836_ok node06_0839_ok

def node09_0842 : Tree := .fork row0841 row0842
theorem node09_0842_ok : replay ⟨474609,480468,468750,480468⟩ node09_0842 = true :=
  replay_fork (b := ⟨474609,480468,468750,480468⟩) row0841_ok row0842_ok

def node08_0842 : Tree := .fork row0840 node09_0842
theorem node08_0842_ok : replay ⟨468750,480468,468750,480468⟩ node08_0842 = true :=
  replay_fork (b := ⟨468750,480468,468750,480468⟩) row0840_ok node09_0842_ok

def node10_0844 : Tree := .fork row0843 row0844
theorem node10_0844_ok : replay ⟨480468,486327,468750,480468⟩ node10_0844 = true :=
  replay_fork (b := ⟨480468,486327,468750,480468⟩) row0843_ok row0844_ok

def node10_0846 : Tree := .fork row0845 row0846
theorem node10_0846_ok : replay ⟨486327,492187,468750,480468⟩ node10_0846 = true :=
  replay_fork (b := ⟨486327,492187,468750,480468⟩) row0845_ok row0846_ok

def node09_0846 : Tree := .fork node10_0844 node10_0846
theorem node09_0846_ok : replay ⟨480468,492187,468750,480468⟩ node09_0846 = true :=
  replay_fork (b := ⟨480468,492187,468750,480468⟩) node10_0844_ok node10_0846_ok

def node10_0849 : Tree := .fork row0848 row0849
theorem node10_0849_ok : replay ⟨486327,492187,480468,492187⟩ node10_0849 = true :=
  replay_fork (b := ⟨486327,492187,480468,492187⟩) row0848_ok row0849_ok

def node09_0849 : Tree := .fork row0847 node10_0849
theorem node09_0849_ok : replay ⟨480468,492187,480468,492187⟩ node09_0849 = true :=
  replay_fork (b := ⟨480468,492187,480468,492187⟩) row0847_ok node10_0849_ok

def node08_0849 : Tree := .fork node09_0846 node09_0849
theorem node08_0849_ok : replay ⟨480468,492187,468750,492187⟩ node08_0849 = true :=
  replay_fork (b := ⟨480468,492187,468750,492187⟩) node09_0846_ok node09_0849_ok

def node07_0849 : Tree := .fork node08_0842 node08_0849
theorem node07_0849_ok : replay ⟨468750,492187,468750,492187⟩ node07_0849 = true :=
  replay_fork (b := ⟨468750,492187,468750,492187⟩) node08_0842_ok node08_0849_ok

def node11_0851 : Tree := .fork row0850 row0851
theorem node11_0851_ok : replay ⟨492187,498046,468750,480468⟩ node11_0851 = true :=
  replay_fork (b := ⟨492187,498046,468750,480468⟩) row0850_ok row0851_ok

def node11_0853 : Tree := .fork row0852 row0853
theorem node11_0853_ok : replay ⟨498046,503906,468750,480468⟩ node11_0853 = true :=
  replay_fork (b := ⟨498046,503906,468750,480468⟩) row0852_ok row0853_ok

def node10_0853 : Tree := .fork node11_0851 node11_0853
theorem node10_0853_ok : replay ⟨492187,503906,468750,480468⟩ node10_0853 = true :=
  replay_fork (b := ⟨492187,503906,468750,480468⟩) node11_0851_ok node11_0853_ok

def node11_0855 : Tree := .fork row0854 row0855
theorem node11_0855_ok : replay ⟨492187,498046,480468,492187⟩ node11_0855 = true :=
  replay_fork (b := ⟨492187,498046,480468,492187⟩) row0854_ok row0855_ok

def node11_0857 : Tree := .fork row0856 row0857
theorem node11_0857_ok : replay ⟨498046,503906,480468,492187⟩ node11_0857 = true :=
  replay_fork (b := ⟨498046,503906,480468,492187⟩) row0856_ok row0857_ok

def node10_0857 : Tree := .fork node11_0855 node11_0857
theorem node10_0857_ok : replay ⟨492187,503906,480468,492187⟩ node10_0857 = true :=
  replay_fork (b := ⟨492187,503906,480468,492187⟩) node11_0855_ok node11_0857_ok

def node09_0857 : Tree := .fork node10_0853 node10_0857
theorem node09_0857_ok : replay ⟨492187,503906,468750,492187⟩ node09_0857 = true :=
  replay_fork (b := ⟨492187,503906,468750,492187⟩) node10_0853_ok node10_0857_ok

def node11_0859 : Tree := .fork row0858 row0859
theorem node11_0859_ok : replay ⟨503906,509765,468750,480468⟩ node11_0859 = true :=
  replay_fork (b := ⟨503906,509765,468750,480468⟩) row0858_ok row0859_ok

def node11_0861 : Tree := .fork row0860 row0861
theorem node11_0861_ok : replay ⟨509765,515625,468750,480468⟩ node11_0861 = true :=
  replay_fork (b := ⟨509765,515625,468750,480468⟩) row0860_ok row0861_ok

def node10_0861 : Tree := .fork node11_0859 node11_0861
theorem node10_0861_ok : replay ⟨503906,515625,468750,480468⟩ node10_0861 = true :=
  replay_fork (b := ⟨503906,515625,468750,480468⟩) node11_0859_ok node11_0861_ok

def node11_0863 : Tree := .fork row0862 row0863
theorem node11_0863_ok : replay ⟨503906,509765,480468,492187⟩ node11_0863 = true :=
  replay_fork (b := ⟨503906,509765,480468,492187⟩) row0862_ok row0863_ok

def node11_0865 : Tree := .fork row0864 row0865
theorem node11_0865_ok : replay ⟨509765,515625,480468,492187⟩ node11_0865 = true :=
  replay_fork (b := ⟨509765,515625,480468,492187⟩) row0864_ok row0865_ok

def node10_0865 : Tree := .fork node11_0863 node11_0865
theorem node10_0865_ok : replay ⟨503906,515625,480468,492187⟩ node10_0865 = true :=
  replay_fork (b := ⟨503906,515625,480468,492187⟩) node11_0863_ok node11_0865_ok

def node09_0865 : Tree := .fork node10_0861 node10_0865
theorem node09_0865_ok : replay ⟨503906,515625,468750,492187⟩ node09_0865 = true :=
  replay_fork (b := ⟨503906,515625,468750,492187⟩) node10_0861_ok node10_0865_ok

def node08_0865 : Tree := .fork node09_0857 node09_0865
theorem node08_0865_ok : replay ⟨492187,515625,468750,492187⟩ node08_0865 = true :=
  replay_fork (b := ⟨492187,515625,468750,492187⟩) node09_0857_ok node09_0865_ok

def node10_0868 : Tree := .fork row0867 row0868
theorem node10_0868_ok : replay ⟨498046,503906,492187,503906⟩ node10_0868 = true :=
  replay_fork (b := ⟨498046,503906,492187,503906⟩) row0867_ok row0868_ok

def node09_0868 : Tree := .fork row0866 node10_0868
theorem node09_0868_ok : replay ⟨492187,503906,492187,503906⟩ node09_0868 = true :=
  replay_fork (b := ⟨492187,503906,492187,503906⟩) row0866_ok node10_0868_ok

def node11_0870 : Tree := .fork row0869 row0870
theorem node11_0870_ok : replay ⟨503906,509765,492187,503906⟩ node11_0870 = true :=
  replay_fork (b := ⟨503906,509765,492187,503906⟩) row0869_ok row0870_ok

def node11_0872 : Tree := .fork row0871 row0872
theorem node11_0872_ok : replay ⟨509765,515625,492187,503906⟩ node11_0872 = true :=
  replay_fork (b := ⟨509765,515625,492187,503906⟩) row0871_ok row0872_ok

def node10_0872 : Tree := .fork node11_0870 node11_0872
theorem node10_0872_ok : replay ⟨503906,515625,492187,503906⟩ node10_0872 = true :=
  replay_fork (b := ⟨503906,515625,492187,503906⟩) node11_0870_ok node11_0872_ok

def node11_0875 : Tree := .fork row0874 row0875
theorem node11_0875_ok : replay ⟨509765,515625,503906,515625⟩ node11_0875 = true :=
  replay_fork (b := ⟨509765,515625,503906,515625⟩) row0874_ok row0875_ok

def node10_0875 : Tree := .fork row0873 node11_0875
theorem node10_0875_ok : replay ⟨503906,515625,503906,515625⟩ node10_0875 = true :=
  replay_fork (b := ⟨503906,515625,503906,515625⟩) row0873_ok node11_0875_ok

def node09_0875 : Tree := .fork node10_0872 node10_0875
theorem node09_0875_ok : replay ⟨503906,515625,492187,515625⟩ node09_0875 = true :=
  replay_fork (b := ⟨503906,515625,492187,515625⟩) node10_0872_ok node10_0875_ok

def node08_0875 : Tree := .fork node09_0868 node09_0875
theorem node08_0875_ok : replay ⟨492187,515625,492187,515625⟩ node08_0875 = true :=
  replay_fork (b := ⟨492187,515625,492187,515625⟩) node09_0868_ok node09_0875_ok

def node07_0875 : Tree := .fork node08_0865 node08_0875
theorem node07_0875_ok : replay ⟨492187,515625,468750,515625⟩ node07_0875 = true :=
  replay_fork (b := ⟨492187,515625,468750,515625⟩) node08_0865_ok node08_0875_ok

def node06_0875 : Tree := .fork node07_0849 node07_0875
theorem node06_0875_ok : replay ⟨468750,515625,468750,515625⟩ node06_0875 = true :=
  replay_fork (b := ⟨468750,515625,468750,515625⟩) node07_0849_ok node07_0875_ok

def node12_0878 : Tree := .fork row0877 row0878
theorem node12_0878_ok : replay ⟨515625,527343,480468,486327⟩ node12_0878 = true :=
  replay_fork (b := ⟨515625,527343,480468,486327⟩) row0877_ok row0878_ok

def node12_0880 : Tree := .fork row0879 row0880
theorem node12_0880_ok : replay ⟨515625,527343,486327,492187⟩ node12_0880 = true :=
  replay_fork (b := ⟨515625,527343,486327,492187⟩) row0879_ok row0880_ok

def node11_0880 : Tree := .fork node12_0878 node12_0880
theorem node11_0880_ok : replay ⟨515625,527343,480468,492187⟩ node11_0880 = true :=
  replay_fork (b := ⟨515625,527343,480468,492187⟩) node12_0878_ok node12_0880_ok

def node10_0880 : Tree := .fork row0876 node11_0880
theorem node10_0880_ok : replay ⟨515625,527343,468750,492187⟩ node10_0880 = true :=
  replay_fork (b := ⟨515625,527343,468750,492187⟩) row0876_ok node11_0880_ok

def node09_0881 : Tree := .fork node10_0880 row0881
theorem node09_0881_ok : replay ⟨515625,539062,468750,492187⟩ node09_0881 = true :=
  replay_fork (b := ⟨515625,539062,468750,492187⟩) node10_0880_ok row0881_ok

def node12_0883 : Tree := .fork row0882 row0883
theorem node12_0883_ok : replay ⟨515625,527343,492187,498046⟩ node12_0883 = true :=
  replay_fork (b := ⟨515625,527343,492187,498046⟩) row0882_ok row0883_ok

def node12_0885 : Tree := .fork row0884 row0885
theorem node12_0885_ok : replay ⟨515625,527343,498046,503906⟩ node12_0885 = true :=
  replay_fork (b := ⟨515625,527343,498046,503906⟩) row0884_ok row0885_ok

def node11_0885 : Tree := .fork node12_0883 node12_0885
theorem node11_0885_ok : replay ⟨515625,527343,492187,503906⟩ node11_0885 = true :=
  replay_fork (b := ⟨515625,527343,492187,503906⟩) node12_0883_ok node12_0885_ok

def node12_0887 : Tree := .fork row0886 row0887
theorem node12_0887_ok : replay ⟨527343,533202,492187,503906⟩ node12_0887 = true :=
  replay_fork (b := ⟨527343,533202,492187,503906⟩) row0886_ok row0887_ok

def node11_0888 : Tree := .fork node12_0887 row0888
theorem node11_0888_ok : replay ⟨527343,539062,492187,503906⟩ node11_0888 = true :=
  replay_fork (b := ⟨527343,539062,492187,503906⟩) node12_0887_ok row0888_ok

def node10_0888 : Tree := .fork node11_0885 node11_0888
theorem node10_0888_ok : replay ⟨515625,539062,492187,503906⟩ node10_0888 = true :=
  replay_fork (b := ⟨515625,539062,492187,503906⟩) node11_0885_ok node11_0888_ok

def node12_0890 : Tree := .fork row0889 row0890
theorem node12_0890_ok : replay ⟨515625,527343,503906,509765⟩ node12_0890 = true :=
  replay_fork (b := ⟨515625,527343,503906,509765⟩) row0889_ok row0890_ok

def node12_0892 : Tree := .fork row0891 row0892
theorem node12_0892_ok : replay ⟨515625,527343,509765,515625⟩ node12_0892 = true :=
  replay_fork (b := ⟨515625,527343,509765,515625⟩) row0891_ok row0892_ok

def node11_0892 : Tree := .fork node12_0890 node12_0892
theorem node11_0892_ok : replay ⟨515625,527343,503906,515625⟩ node11_0892 = true :=
  replay_fork (b := ⟨515625,527343,503906,515625⟩) node12_0890_ok node12_0892_ok

def node12_0894 : Tree := .fork row0893 row0894
theorem node12_0894_ok : replay ⟨527343,533202,503906,515625⟩ node12_0894 = true :=
  replay_fork (b := ⟨527343,533202,503906,515625⟩) row0893_ok row0894_ok

def node12_0896 : Tree := .fork row0895 row0896
theorem node12_0896_ok : replay ⟨533202,539062,503906,515625⟩ node12_0896 = true :=
  replay_fork (b := ⟨533202,539062,503906,515625⟩) row0895_ok row0896_ok

def node11_0896 : Tree := .fork node12_0894 node12_0896
theorem node11_0896_ok : replay ⟨527343,539062,503906,515625⟩ node11_0896 = true :=
  replay_fork (b := ⟨527343,539062,503906,515625⟩) node12_0894_ok node12_0896_ok

def node10_0896 : Tree := .fork node11_0892 node11_0896
theorem node10_0896_ok : replay ⟨515625,539062,503906,515625⟩ node10_0896 = true :=
  replay_fork (b := ⟨515625,539062,503906,515625⟩) node11_0892_ok node11_0896_ok

def node09_0896 : Tree := .fork node10_0888 node10_0896
theorem node09_0896_ok : replay ⟨515625,539062,492187,515625⟩ node09_0896 = true :=
  replay_fork (b := ⟨515625,539062,492187,515625⟩) node10_0888_ok node10_0896_ok

def node08_0896 : Tree := .fork node09_0881 node09_0896
theorem node08_0896_ok : replay ⟨515625,539062,468750,515625⟩ node08_0896 = true :=
  replay_fork (b := ⟨515625,539062,468750,515625⟩) node09_0881_ok node09_0896_ok

def node11_0900 : Tree := .fork row0899 row0900
theorem node11_0900_ok : replay ⟨539062,550781,503906,515625⟩ node11_0900 = true :=
  replay_fork (b := ⟨539062,550781,503906,515625⟩) row0899_ok row0900_ok

def node10_0900 : Tree := .fork row0898 node11_0900
theorem node10_0900_ok : replay ⟨539062,550781,492187,515625⟩ node10_0900 = true :=
  replay_fork (b := ⟨539062,550781,492187,515625⟩) row0898_ok node11_0900_ok

def node09_0901 : Tree := .fork node10_0900 row0901
theorem node09_0901_ok : replay ⟨539062,562500,492187,515625⟩ node09_0901 = true :=
  replay_fork (b := ⟨539062,562500,492187,515625⟩) node10_0900_ok row0901_ok

def node08_0901 : Tree := .fork row0897 node09_0901
theorem node08_0901_ok : replay ⟨539062,562500,468750,515625⟩ node08_0901 = true :=
  replay_fork (b := ⟨539062,562500,468750,515625⟩) row0897_ok node09_0901_ok

def node07_0901 : Tree := .fork node08_0896 node08_0901
theorem node07_0901_ok : replay ⟨515625,562500,468750,515625⟩ node07_0901 = true :=
  replay_fork (b := ⟨515625,562500,468750,515625⟩) node08_0896_ok node08_0901_ok

def node10_0904 : Tree := .fork row0903 row0904
theorem node10_0904_ok : replay ⟨521484,527343,515625,527343⟩ node10_0904 = true :=
  replay_fork (b := ⟨521484,527343,515625,527343⟩) row0903_ok row0904_ok

def node09_0904 : Tree := .fork row0902 node10_0904
theorem node09_0904_ok : replay ⟨515625,527343,515625,527343⟩ node09_0904 = true :=
  replay_fork (b := ⟨515625,527343,515625,527343⟩) row0902_ok node10_0904_ok

def node11_0906 : Tree := .fork row0905 row0906
theorem node11_0906_ok : replay ⟨527343,533202,515625,527343⟩ node11_0906 = true :=
  replay_fork (b := ⟨527343,533202,515625,527343⟩) row0905_ok row0906_ok

def node11_0908 : Tree := .fork row0907 row0908
theorem node11_0908_ok : replay ⟨533202,539062,515625,527343⟩ node11_0908 = true :=
  replay_fork (b := ⟨533202,539062,515625,527343⟩) row0907_ok row0908_ok

def node10_0908 : Tree := .fork node11_0906 node11_0908
theorem node10_0908_ok : replay ⟨527343,539062,515625,527343⟩ node10_0908 = true :=
  replay_fork (b := ⟨527343,539062,515625,527343⟩) node11_0906_ok node11_0908_ok

def node11_0911 : Tree := .fork row0910 row0911
theorem node11_0911_ok : replay ⟨533202,539062,527343,539062⟩ node11_0911 = true :=
  replay_fork (b := ⟨533202,539062,527343,539062⟩) row0910_ok row0911_ok

def node10_0911 : Tree := .fork row0909 node11_0911
theorem node10_0911_ok : replay ⟨527343,539062,527343,539062⟩ node10_0911 = true :=
  replay_fork (b := ⟨527343,539062,527343,539062⟩) row0909_ok node11_0911_ok

def node09_0911 : Tree := .fork node10_0908 node10_0911
theorem node09_0911_ok : replay ⟨527343,539062,515625,539062⟩ node09_0911 = true :=
  replay_fork (b := ⟨527343,539062,515625,539062⟩) node10_0908_ok node10_0911_ok

def node08_0911 : Tree := .fork node09_0904 node09_0911
theorem node08_0911_ok : replay ⟨515625,539062,515625,539062⟩ node08_0911 = true :=
  replay_fork (b := ⟨515625,539062,515625,539062⟩) node09_0904_ok node09_0911_ok

def node12_0913 : Tree := .fork row0912 row0913
theorem node12_0913_ok : replay ⟨539062,544921,515625,527343⟩ node12_0913 = true :=
  replay_fork (b := ⟨539062,544921,515625,527343⟩) row0912_ok row0913_ok

def node12_0915 : Tree := .fork row0914 row0915
theorem node12_0915_ok : replay ⟨544921,550781,515625,527343⟩ node12_0915 = true :=
  replay_fork (b := ⟨544921,550781,515625,527343⟩) row0914_ok row0915_ok

def node11_0915 : Tree := .fork node12_0913 node12_0915
theorem node11_0915_ok : replay ⟨539062,550781,515625,527343⟩ node11_0915 = true :=
  replay_fork (b := ⟨539062,550781,515625,527343⟩) node12_0913_ok node12_0915_ok

def node12_0917 : Tree := .fork row0916 row0917
theorem node12_0917_ok : replay ⟨539062,544921,527343,539062⟩ node12_0917 = true :=
  replay_fork (b := ⟨539062,544921,527343,539062⟩) row0916_ok row0917_ok

def node12_0919 : Tree := .fork row0918 row0919
theorem node12_0919_ok : replay ⟨544921,550781,527343,539062⟩ node12_0919 = true :=
  replay_fork (b := ⟨544921,550781,527343,539062⟩) row0918_ok row0919_ok

def node11_0919 : Tree := .fork node12_0917 node12_0919
theorem node11_0919_ok : replay ⟨539062,550781,527343,539062⟩ node11_0919 = true :=
  replay_fork (b := ⟨539062,550781,527343,539062⟩) node12_0917_ok node12_0919_ok

def node10_0919 : Tree := .fork node11_0915 node11_0919
theorem node10_0919_ok : replay ⟨539062,550781,515625,539062⟩ node10_0919 = true :=
  replay_fork (b := ⟨539062,550781,515625,539062⟩) node11_0915_ok node11_0919_ok

def node12_0922 : Tree := .fork row0921 row0922
theorem node12_0922_ok : replay ⟨550781,556640,527343,539062⟩ node12_0922 = true :=
  replay_fork (b := ⟨550781,556640,527343,539062⟩) row0921_ok row0922_ok

def node11_0923 : Tree := .fork node12_0922 row0923
theorem node11_0923_ok : replay ⟨550781,562500,527343,539062⟩ node11_0923 = true :=
  replay_fork (b := ⟨550781,562500,527343,539062⟩) node12_0922_ok row0923_ok

def node10_0923 : Tree := .fork row0920 node11_0923
theorem node10_0923_ok : replay ⟨550781,562500,515625,539062⟩ node10_0923 = true :=
  replay_fork (b := ⟨550781,562500,515625,539062⟩) row0920_ok node11_0923_ok

def node09_0923 : Tree := .fork node10_0919 node10_0923
theorem node09_0923_ok : replay ⟨539062,562500,515625,539062⟩ node09_0923 = true :=
  replay_fork (b := ⟨539062,562500,515625,539062⟩) node10_0919_ok node10_0923_ok

def node11_0926 : Tree := .fork row0925 row0926
theorem node11_0926_ok : replay ⟨544921,550781,539062,550781⟩ node11_0926 = true :=
  replay_fork (b := ⟨544921,550781,539062,550781⟩) row0925_ok row0926_ok

def node10_0926 : Tree := .fork row0924 node11_0926
theorem node10_0926_ok : replay ⟨539062,550781,539062,550781⟩ node10_0926 = true :=
  replay_fork (b := ⟨539062,550781,539062,550781⟩) row0924_ok node11_0926_ok

def node12_0928 : Tree := .fork row0927 row0928
theorem node12_0928_ok : replay ⟨550781,556640,539062,550781⟩ node12_0928 = true :=
  replay_fork (b := ⟨550781,556640,539062,550781⟩) row0927_ok row0928_ok

def node12_0930 : Tree := .fork row0929 row0930
theorem node12_0930_ok : replay ⟨556640,562500,539062,550781⟩ node12_0930 = true :=
  replay_fork (b := ⟨556640,562500,539062,550781⟩) row0929_ok row0930_ok

def node11_0930 : Tree := .fork node12_0928 node12_0930
theorem node11_0930_ok : replay ⟨550781,562500,539062,550781⟩ node11_0930 = true :=
  replay_fork (b := ⟨550781,562500,539062,550781⟩) node12_0928_ok node12_0930_ok

def node12_0933 : Tree := .fork row0932 row0933
theorem node12_0933_ok : replay ⟨556640,562500,550781,562500⟩ node12_0933 = true :=
  replay_fork (b := ⟨556640,562500,550781,562500⟩) row0932_ok row0933_ok

def node11_0933 : Tree := .fork row0931 node12_0933
theorem node11_0933_ok : replay ⟨550781,562500,550781,562500⟩ node11_0933 = true :=
  replay_fork (b := ⟨550781,562500,550781,562500⟩) row0931_ok node12_0933_ok

def node10_0933 : Tree := .fork node11_0930 node11_0933
theorem node10_0933_ok : replay ⟨550781,562500,539062,562500⟩ node10_0933 = true :=
  replay_fork (b := ⟨550781,562500,539062,562500⟩) node11_0930_ok node11_0933_ok

def node09_0933 : Tree := .fork node10_0926 node10_0933
theorem node09_0933_ok : replay ⟨539062,562500,539062,562500⟩ node09_0933 = true :=
  replay_fork (b := ⟨539062,562500,539062,562500⟩) node10_0926_ok node10_0933_ok

def node08_0933 : Tree := .fork node09_0923 node09_0933
theorem node08_0933_ok : replay ⟨539062,562500,515625,562500⟩ node08_0933 = true :=
  replay_fork (b := ⟨539062,562500,515625,562500⟩) node09_0923_ok node09_0933_ok

def node07_0933 : Tree := .fork node08_0911 node08_0933
theorem node07_0933_ok : replay ⟨515625,562500,515625,562500⟩ node07_0933 = true :=
  replay_fork (b := ⟨515625,562500,515625,562500⟩) node08_0911_ok node08_0933_ok

def node06_0933 : Tree := .fork node07_0901 node07_0933
theorem node06_0933_ok : replay ⟨515625,562500,468750,562500⟩ node06_0933 = true :=
  replay_fork (b := ⟨515625,562500,468750,562500⟩) node07_0901_ok node07_0933_ok

def node05_0933 : Tree := .fork node06_0875 node06_0933
theorem node05_0933_ok : replay ⟨468750,562500,468750,562500⟩ node05_0933 = true :=
  replay_fork (b := ⟨468750,562500,468750,562500⟩) node06_0875_ok node06_0933_ok

def node04_0933 : Tree := .fork node05_0839 node05_0933
theorem node04_0933_ok : replay ⟨468750,562500,375000,562500⟩ node04_0933 = true :=
  replay_fork (b := ⟨468750,562500,375000,562500⟩) node05_0839_ok node05_0933_ok

def node03_0933 : Tree := .fork node04_0788 node04_0933
theorem node03_0933_ok : replay ⟨375000,562500,375000,562500⟩ node03_0933 = true :=
  replay_fork (b := ⟨375000,562500,375000,562500⟩) node04_0788_ok node04_0933_ok

def node13_0939 : Tree := .fork row0938 row0939
theorem node13_0939_ok : replay ⟨562500,574218,544921,550781⟩ node13_0939 = true :=
  replay_fork (b := ⟨562500,574218,544921,550781⟩) row0938_ok row0939_ok

def node12_0939 : Tree := .fork row0937 node13_0939
theorem node12_0939_ok : replay ⟨562500,574218,539062,550781⟩ node12_0939 = true :=
  replay_fork (b := ⟨562500,574218,539062,550781⟩) row0937_ok node13_0939_ok

def node11_0940 : Tree := .fork node12_0939 row0940
theorem node11_0940_ok : replay ⟨562500,585937,539062,550781⟩ node11_0940 = true :=
  replay_fork (b := ⟨562500,585937,539062,550781⟩) node12_0939_ok row0940_ok

def node13_0942 : Tree := .fork row0941 row0942
theorem node13_0942_ok : replay ⟨562500,574218,550781,556640⟩ node13_0942 = true :=
  replay_fork (b := ⟨562500,574218,550781,556640⟩) row0941_ok row0942_ok

def node13_0944 : Tree := .fork row0943 row0944
theorem node13_0944_ok : replay ⟨562500,574218,556640,562500⟩ node13_0944 = true :=
  replay_fork (b := ⟨562500,574218,556640,562500⟩) row0943_ok row0944_ok

def node12_0944 : Tree := .fork node13_0942 node13_0944
theorem node12_0944_ok : replay ⟨562500,574218,550781,562500⟩ node12_0944 = true :=
  replay_fork (b := ⟨562500,574218,550781,562500⟩) node13_0942_ok node13_0944_ok

def node11_0945 : Tree := .fork node12_0944 row0945
theorem node11_0945_ok : replay ⟨562500,585937,550781,562500⟩ node11_0945 = true :=
  replay_fork (b := ⟨562500,585937,550781,562500⟩) node12_0944_ok row0945_ok

def node10_0945 : Tree := .fork node11_0940 node11_0945
theorem node10_0945_ok : replay ⟨562500,585937,539062,562500⟩ node10_0945 = true :=
  replay_fork (b := ⟨562500,585937,539062,562500⟩) node11_0940_ok node11_0945_ok

def node09_0945 : Tree := .fork row0936 node10_0945
theorem node09_0945_ok : replay ⟨562500,585937,515625,562500⟩ node09_0945 = true :=
  replay_fork (b := ⟨562500,585937,515625,562500⟩) row0936_ok node10_0945_ok

def node08_0946 : Tree := .fork node09_0945 row0946
theorem node08_0946_ok : replay ⟨562500,609375,515625,562500⟩ node08_0946 = true :=
  replay_fork (b := ⟨562500,609375,515625,562500⟩) node09_0945_ok row0946_ok

def node07_0946 : Tree := .fork row0935 node08_0946
theorem node07_0946_ok : replay ⟨562500,609375,468750,562500⟩ node07_0946 = true :=
  replay_fork (b := ⟨562500,609375,468750,562500⟩) row0935_ok node08_0946_ok

def node06_0947 : Tree := .fork node07_0946 row0947
theorem node06_0947_ok : replay ⟨562500,656250,468750,562500⟩ node06_0947 = true :=
  replay_fork (b := ⟨562500,656250,468750,562500⟩) node07_0946_ok row0947_ok

def node05_0947 : Tree := .fork row0934 node06_0947
theorem node05_0947_ok : replay ⟨562500,656250,375000,562500⟩ node05_0947 = true :=
  replay_fork (b := ⟨562500,656250,375000,562500⟩) row0934_ok node06_0947_ok

def node04_0948 : Tree := .fork node05_0947 row0948
theorem node04_0948_ok : replay ⟨562500,750000,375000,562500⟩ node04_0948 = true :=
  replay_fork (b := ⟨562500,750000,375000,562500⟩) node05_0947_ok row0948_ok

def node09_0951 : Tree := .fork row0950 row0951
theorem node09_0951_ok : replay ⟨568359,574218,562500,574218⟩ node09_0951 = true :=
  replay_fork (b := ⟨568359,574218,562500,574218⟩) row0950_ok row0951_ok

def node08_0951 : Tree := .fork row0949 node09_0951
theorem node08_0951_ok : replay ⟨562500,574218,562500,574218⟩ node08_0951 = true :=
  replay_fork (b := ⟨562500,574218,562500,574218⟩) row0949_ok node09_0951_ok

def node10_0953 : Tree := .fork row0952 row0953
theorem node10_0953_ok : replay ⟨574218,580077,562500,574218⟩ node10_0953 = true :=
  replay_fork (b := ⟨574218,580077,562500,574218⟩) row0952_ok row0953_ok

def node09_0954 : Tree := .fork node10_0953 row0954
theorem node09_0954_ok : replay ⟨574218,585937,562500,574218⟩ node09_0954 = true :=
  replay_fork (b := ⟨574218,585937,562500,574218⟩) node10_0953_ok row0954_ok

def node10_0957 : Tree := .fork row0956 row0957
theorem node10_0957_ok : replay ⟨580077,585937,574218,585937⟩ node10_0957 = true :=
  replay_fork (b := ⟨580077,585937,574218,585937⟩) row0956_ok row0957_ok

def node09_0957 : Tree := .fork row0955 node10_0957
theorem node09_0957_ok : replay ⟨574218,585937,574218,585937⟩ node09_0957 = true :=
  replay_fork (b := ⟨574218,585937,574218,585937⟩) row0955_ok node10_0957_ok

def node08_0957 : Tree := .fork node09_0954 node09_0957
theorem node08_0957_ok : replay ⟨574218,585937,562500,585937⟩ node08_0957 = true :=
  replay_fork (b := ⟨574218,585937,562500,585937⟩) node09_0954_ok node09_0957_ok

def node07_0957 : Tree := .fork node08_0951 node08_0957
theorem node07_0957_ok : replay ⟨562500,585937,562500,585937⟩ node07_0957 = true :=
  replay_fork (b := ⟨562500,585937,562500,585937⟩) node08_0951_ok node08_0957_ok

def node10_0960 : Tree := .fork row0959 row0960
theorem node10_0960_ok : replay ⟨585937,597656,574218,585937⟩ node10_0960 = true :=
  replay_fork (b := ⟨585937,597656,574218,585937⟩) row0959_ok row0960_ok

def node09_0960 : Tree := .fork row0958 node10_0960
theorem node09_0960_ok : replay ⟨585937,597656,562500,585937⟩ node09_0960 = true :=
  replay_fork (b := ⟨585937,597656,562500,585937⟩) row0958_ok node10_0960_ok

def node08_0961 : Tree := .fork node09_0960 row0961
theorem node08_0961_ok : replay ⟨585937,609375,562500,585937⟩ node08_0961 = true :=
  replay_fork (b := ⟨585937,609375,562500,585937⟩) node09_0960_ok row0961_ok

def node09_0963 : Tree := .fork row0962 row0963
theorem node09_0963_ok : replay ⟨585937,597656,585937,597656⟩ node09_0963 = true :=
  replay_fork (b := ⟨585937,597656,585937,597656⟩) row0962_ok row0963_ok

def node10_0966 : Tree := .fork row0965 row0966
theorem node10_0966_ok : replay ⟨597656,609375,597656,609375⟩ node10_0966 = true :=
  replay_fork (b := ⟨597656,609375,597656,609375⟩) row0965_ok row0966_ok

def node09_0966 : Tree := .fork row0964 node10_0966
theorem node09_0966_ok : replay ⟨597656,609375,585937,609375⟩ node09_0966 = true :=
  replay_fork (b := ⟨597656,609375,585937,609375⟩) row0964_ok node10_0966_ok

def node08_0966 : Tree := .fork node09_0963 node09_0966
theorem node08_0966_ok : replay ⟨585937,609375,585937,609375⟩ node08_0966 = true :=
  replay_fork (b := ⟨585937,609375,585937,609375⟩) node09_0963_ok node09_0966_ok

def node07_0966 : Tree := .fork node08_0961 node08_0966
theorem node07_0966_ok : replay ⟨585937,609375,562500,609375⟩ node07_0966 = true :=
  replay_fork (b := ⟨585937,609375,562500,609375⟩) node08_0961_ok node08_0966_ok

def node06_0966 : Tree := .fork node07_0957 node07_0966
theorem node06_0966_ok : replay ⟨562500,609375,562500,609375⟩ node06_0966 = true :=
  replay_fork (b := ⟨562500,609375,562500,609375⟩) node07_0957_ok node07_0966_ok

def node07_0968 : Tree := .fork row0967 row0968
theorem node07_0968_ok : replay ⟨609375,656250,562500,609375⟩ node07_0968 = true :=
  replay_fork (b := ⟨609375,656250,562500,609375⟩) row0967_ok row0968_ok

def node08_0970 : Tree := .fork row0969 row0970
theorem node08_0970_ok : replay ⟨609375,632812,609375,632812⟩ node08_0970 = true :=
  replay_fork (b := ⟨609375,632812,609375,632812⟩) row0969_ok row0970_ok

def node09_0973 : Tree := .fork row0972 row0973
theorem node09_0973_ok : replay ⟨632812,656250,632812,656250⟩ node09_0973 = true :=
  replay_fork (b := ⟨632812,656250,632812,656250⟩) row0972_ok row0973_ok

def node08_0973 : Tree := .fork row0971 node09_0973
theorem node08_0973_ok : replay ⟨632812,656250,609375,656250⟩ node08_0973 = true :=
  replay_fork (b := ⟨632812,656250,609375,656250⟩) row0971_ok node09_0973_ok

def node07_0973 : Tree := .fork node08_0970 node08_0973
theorem node07_0973_ok : replay ⟨609375,656250,609375,656250⟩ node07_0973 = true :=
  replay_fork (b := ⟨609375,656250,609375,656250⟩) node08_0970_ok node08_0973_ok

def node06_0973 : Tree := .fork node07_0968 node07_0973
theorem node06_0973_ok : replay ⟨609375,656250,562500,656250⟩ node06_0973 = true :=
  replay_fork (b := ⟨609375,656250,562500,656250⟩) node07_0968_ok node07_0973_ok

def node05_0973 : Tree := .fork node06_0966 node06_0973
theorem node05_0973_ok : replay ⟨562500,656250,562500,656250⟩ node05_0973 = true :=
  replay_fork (b := ⟨562500,656250,562500,656250⟩) node06_0966_ok node06_0973_ok

def node06_0975 : Tree := .fork row0974 row0975
theorem node06_0975_ok : replay ⟨656250,750000,562500,656250⟩ node06_0975 = true :=
  replay_fork (b := ⟨656250,750000,562500,656250⟩) row0974_ok row0975_ok

def node07_0977 : Tree := .fork row0976 row0977
theorem node07_0977_ok : replay ⟨656250,703125,656250,703125⟩ node07_0977 = true :=
  replay_fork (b := ⟨656250,703125,656250,703125⟩) row0976_ok row0977_ok

def node08_0979 : Tree := .fork row0978 row0979
theorem node08_0979_ok : replay ⟨703125,750000,656250,703125⟩ node08_0979 = true :=
  replay_fork (b := ⟨703125,750000,656250,703125⟩) row0978_ok row0979_ok

def node10_0983 : Tree := .fork row0982 row0983
theorem node10_0983_ok : replay ⟨726562,750000,726562,750000⟩ node10_0983 = true :=
  replay_fork (b := ⟨726562,750000,726562,750000⟩) row0982_ok row0983_ok

def node09_0983 : Tree := .fork row0981 node10_0983
theorem node09_0983_ok : replay ⟨726562,750000,703125,750000⟩ node09_0983 = true :=
  replay_fork (b := ⟨726562,750000,703125,750000⟩) row0981_ok node10_0983_ok

def node08_0983 : Tree := .fork row0980 node09_0983
theorem node08_0983_ok : replay ⟨703125,750000,703125,750000⟩ node08_0983 = true :=
  replay_fork (b := ⟨703125,750000,703125,750000⟩) row0980_ok node09_0983_ok

def node07_0983 : Tree := .fork node08_0979 node08_0983
theorem node07_0983_ok : replay ⟨703125,750000,656250,750000⟩ node07_0983 = true :=
  replay_fork (b := ⟨703125,750000,656250,750000⟩) node08_0979_ok node08_0983_ok

def node06_0983 : Tree := .fork node07_0977 node07_0983
theorem node06_0983_ok : replay ⟨656250,750000,656250,750000⟩ node06_0983 = true :=
  replay_fork (b := ⟨656250,750000,656250,750000⟩) node07_0977_ok node07_0983_ok

def node05_0983 : Tree := .fork node06_0975 node06_0983
theorem node05_0983_ok : replay ⟨656250,750000,562500,750000⟩ node05_0983 = true :=
  replay_fork (b := ⟨656250,750000,562500,750000⟩) node06_0975_ok node06_0983_ok

def node04_0983 : Tree := .fork node05_0973 node05_0983
theorem node04_0983_ok : replay ⟨562500,750000,562500,750000⟩ node04_0983 = true :=
  replay_fork (b := ⟨562500,750000,562500,750000⟩) node05_0973_ok node05_0983_ok

def node03_0983 : Tree := .fork node04_0948 node04_0983
theorem node03_0983_ok : replay ⟨562500,750000,375000,750000⟩ node03_0983 = true :=
  replay_fork (b := ⟨562500,750000,375000,750000⟩) node04_0948_ok node04_0983_ok

def node02_0983 : Tree := .fork node03_0933 node03_0983
theorem node02_0983_ok : replay ⟨375000,750000,375000,750000⟩ node02_0983 = true :=
  replay_fork (b := ⟨375000,750000,375000,750000⟩) node03_0933_ok node03_0983_ok

def node01_0983 : Tree := .fork node02_0665 node02_0983
theorem node01_0983_ok : replay ⟨375000,750000,0,750000⟩ node01_0983 = true :=
  replay_fork (b := ⟨375000,750000,0,750000⟩) node02_0665_ok node02_0983_ok

def certificate : Tree := .fork node01_0578 node01_0983
theorem certificate_ok : replay ⟨0,750000,0,750000⟩ certificate = true :=
  replay_fork (b := ⟨0,750000,0,750000⟩) node01_0578_ok node01_0983_ok

theorem certificate_coverage_valid (p q : ℚ) (hq : 0 ≤ q) (ho : q ≤ p)
    (hp : p ≤ 3/4) :
    ∃ b t, (b,t) ∈ entries certificate ∧ Contains b (1000000*p) (1000000*q) ∧
      leaf b t = true := by
  apply replay_sound certificate rootBox certificate_ok _ _ (by linarith)
  dsimp only [rootBox, Contains]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Vizing73.Cert
