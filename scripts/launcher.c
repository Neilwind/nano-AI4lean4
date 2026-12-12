/* Tiny Unicode Windows GUI entry point. Uses only the system loader and Win32.
   Do not pass untrusted text to a shell. Both child commands are constant. */
typedef unsigned short W;
typedef unsigned long D;
typedef void *H;
typedef struct {
    D size;
    W *reserved, *desktop, *title;
    D x,y,width,height,cols,rows,attributes,flags;
    unsigned short show,count;
    void *storage;
    H in,out,err;
} Startup;
typedef struct { H process,thread; D pid,tid; } Process;
#define API __declspec(dllimport)
API D GetModuleFileNameW(H,W*,D);
API W *GetCommandLineW(void);
API W **CommandLineToArgvW(W*,int*);
API int lstrcmpW(const W*,const W*);
API int CreateProcessW(const W*,W*,H,H,int,D,H,const W*,Startup*,Process*);
API D WaitForSingleObject(H,D);
API int GetExitCodeProcess(H,D*);
API int CloseHandle(H);
API void *LocalFree(void *);
API int MessageBoxW(H,const W*,const W*,D);
API __declspec(noreturn) void ExitProcess(D);

static Startup startup;
static Process child;
static W root[32768], exe[32768];
static W gui[]=L"pythonw.exe -E -s -B -X utf8 app\\gui.py";
static W test[]=L"pythonw.exe -E -s -B -X utf8 app\\nano.py doctor --desktop";
static const W python[]=L"app\\runtime\\python\\pythonw.exe";

void NanoMain(void) {
    int count=0;
    W **args=CommandLineToArgvW(GetCommandLineW(),&count);
    int quiet=args && count==2 && !lstrcmpW(args[1],L"--self-test");
    if(args) LocalFree(args);
    D n=GetModuleFileNameW(0,root,32768);
    D status=1;
    if(n && n<32768) {
        while(n && root[n-1]!='\\') --n;
        if(n && n+sizeof(python)/sizeof(W) < 32768) {
            root[n]=0;
            for(D j=0; j<n; ++j) exe[j]=root[j];
            for(D j=0; j<sizeof(python)/sizeof(W); ++j) exe[n+j]=python[j];
            startup.size=sizeof(startup);
            if(CreateProcessW(exe,quiet?test:gui,0,0,0,0x08000000,0,root,&startup,&child)) {
                CloseHandle(child.thread);
                WaitForSingleObject(child.process,0xffffffffUL);
                GetExitCodeProcess(child.process,&status);
                CloseHandle(child.process);
            }
        }
    }
    if(status && !quiet)
        MessageBoxW(0,L"启动失败。请完整解压到可写的短路径，保留 app 文件夹，然后双击「环境自检.cmd」。\n\nExtract the entire ZIP to a writable folder and keep app next to NanoLean.exe.",L"NanoLean",0x10);
    ExitProcess(status);
}
