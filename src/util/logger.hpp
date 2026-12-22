#pragma once

#include <cstdio>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>

namespace helix {

class LogProxy {
public:
    static constexpr int LOGLEVEL_OFF   = 0;
    static constexpr int LOGLEVEL_FATAL = 1;
    static constexpr int LOGLEVEL_ERROR = 2;
    static constexpr int LOGLEVEL_WARN  = 3;
    static constexpr int LOGLEVEL_INFO  = 4;
    static constexpr int LOGLEVEL_DEBUG = 5;
    static constexpr int LOGLEVEL_TRACE = 6;

    virtual ~LogProxy() = default;

    int get_loglevel() const noexcept { return level_; }
    void set_loglevel(int level) noexcept { level_ = level; }

    bool is_fatal_enabled() const noexcept { return level_ >= LOGLEVEL_FATAL; }
    bool is_error_enabled() const noexcept { return level_ >= LOGLEVEL_ERROR; }
    bool is_warn_enabled()  const noexcept { return level_ >= LOGLEVEL_WARN; }
    bool is_info_enabled()  const noexcept { return level_ >= LOGLEVEL_INFO; }
    bool is_debug_enabled() const noexcept { return level_ >= LOGLEVEL_DEBUG; }
    bool is_trace_enabled() const noexcept { return level_ >= LOGLEVEL_TRACE; }

    virtual void log(int level, const std::string& msg) = 0;

    void fatal(const std::string& msg) { if (is_fatal_enabled()) log(LOGLEVEL_FATAL, msg); }
    void error(const std::string& msg) { if (is_error_enabled()) log(LOGLEVEL_ERROR, msg); }
    void warn (const std::string& msg) { if (is_warn_enabled())  log(LOGLEVEL_WARN,  msg); }
    void info (const std::string& msg) { if (is_info_enabled())  log(LOGLEVEL_INFO,  msg); }
    void debug(const std::string& msg) { if (is_debug_enabled()) log(LOGLEVEL_DEBUG, msg); }
    void trace(const std::string& msg) { if (is_trace_enabled()) log(LOGLEVEL_TRACE, msg); }

    virtual void out_of_memory(const char* msg) {
        std::cerr << "FATAL - " << msg << "\n";
    }

    virtual bool can_change_destination() const { return false; }
    virtual void change_destination(const std::string& /*dest*/) {}
    virtual std::string get_destination() const { return "stderr"; }

protected:
    int level_ = LOGLEVEL_INFO;
};

class DefaultLogger : public LogProxy {
public:
    DefaultLogger() { level_ = LOGLEVEL_INFO; }

    void log(int level, const std::string& msg) override {
        const char* prefix = "";
        switch (level) {
            case LOGLEVEL_FATAL: prefix = "FATAL - "; break;
            case LOGLEVEL_ERROR: prefix = "ERROR - "; break;
            case LOGLEVEL_WARN:  prefix = "WARN - "; break;
            case LOGLEVEL_INFO:  prefix = "INFO - "; break;
            case LOGLEVEL_DEBUG: prefix = "DEBUG - "; break;
            case LOGLEVEL_TRACE: prefix = "TRACE - "; break;
            default: break;
        }
        *out_ << prefix << msg << "\n";
        out_->flush();
    }

    bool can_change_destination() const override { return true; }

    void change_destination(const std::string& new_dest) override {
        if (new_dest == "stdout") {
            file_out_.reset();
            out_ = &std::cout;
            dest_ = "stdout";
        } else if (new_dest == "stderr") {
            file_out_.reset();
            out_ = &std::cerr;
            dest_ = "stderr";
        } else {
            auto fs = std::make_unique<std::ofstream>(new_dest);
            if (!fs->is_open()) {
                throw std::runtime_error("Cannot open log file: " + new_dest);
            }
            file_out_ = std::move(fs);
            out_ = file_out_.get();
            dest_ = new_dest;
        }
    }

    std::string get_destination() const override { return dest_; }

private:
    std::string dest_ = "stderr";
    std::unique_ptr<std::ofstream> file_out_;
    std::ostream* out_ = &std::cerr;
};

class NullLogger : public LogProxy {
public:
    NullLogger() { level_ = LOGLEVEL_OFF; }
    void log(int /*level*/, const std::string& /*msg*/) override {}
    void out_of_memory(const char* /*msg*/) override {}
};

} // namespace helix
